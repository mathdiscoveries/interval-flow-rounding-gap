/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IntervalFlowRoundingGap.Paths

/-!
# Connected Components, Spanning Trees, and Canonical Tree-Cut Flows
(`IntervalFlowRoundingGap.Trees`)

Pure-kernel spanning-tree infrastructure on finite indexed multigraphs:
1. Connected-component counting (`undirComp`, `numComps`), exact edge-insertion component drop,
   and `|V| ≤ numComps S + |S|`.
2. Greedy forest extension (`exists_spanningTree_between`) yielding both `exists_fySpanningTree`
   and spanning subtrees inside connected subgraphs (used in Theorem 4).
3. Tree-cut two-component theorem (`spanningTree_erase_cut`), exact equality between `treeFlow`
   and simple tree-path unit flows (`treeFlow_eq_simple_walkFlow`), and conservation/feasibility of
   `treeFlowEst` (`treeFlowEst_feasible`).
-/

@[expose] public section

namespace IntervalFlowRoundingGap

/-! ### 1. Connected Components and Edge-Insertion Formula -/

/-- Connected component of vertex `u` in the subgraph `(V, S)`. -/
noncomputable def undirComp {V E : Type} [Fintype V] (src dst : E → V) (S : Finset E) (u : V) :
    Finset V :=
  open Classical in
  Finset.univ.filter fun v => UndirReachable src dst S u v

/-- Number of connected components of `(V, S)`. -/
noncomputable def numComps {V E : Type} [Fintype V] (src dst : E → V) (S : Finset E) : ℕ :=
  open Classical in
  (Finset.univ.image (undirComp src dst S)).card

lemma mem_undirComp {V E : Type} [Fintype V] (src dst : E → V) (S : Finset E) (u v : V) :
    v ∈ undirComp src dst S u ↔ UndirReachable src dst S u v := by
  classical simp [undirComp]

lemma undirComp_eq_iff {V E : Type} [Fintype V] (src dst : E → V) (S : Finset E) (u v : V) :
    undirComp src dst S u = undirComp src dst S v ↔ UndirReachable src dst S u v := by
  constructor
  · intro heq
    have hv : v ∈ undirComp src dst S v :=
      (mem_undirComp src dst S v v).mpr (undirReachable_refl _ _ _ _)
    rw [← heq] at hv
    exact (mem_undirComp src dst S u v).mp hv
  · intro huv
    ext z
    simp only [mem_undirComp]
    exact ⟨fun huz => undirReachable_trans (undirReachable_symm huv) huz,
      fun hvz => undirReachable_trans huv hvz⟩

lemma numComps_empty {V E : Type} [Fintype V] (src dst : E → V) :
    numComps src dst (∅ : Finset E) = Fintype.card V := by
  classical
  unfold numComps
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro u v heq
    have huv := (undirComp_eq_iff src dst ∅ u v).mp heq
    obtain ⟨p⟩ := huv
    cases p with
    | nil _ => rfl
    | cons a _ _ _ => exact absurd a.1.2 (Finset.notMem_empty _)

lemma numComps_eq_one_iff {V E : Type} [Fintype V] [Nonempty V] (src dst : E → V) (S : Finset E) :
    numComps src dst S = 1 ↔ UndirConnected src dst S := by
  classical
  unfold numComps
  constructor
  · intro h1 u v
    rw [Finset.card_eq_one] at h1
    obtain ⟨C, hC⟩ := h1
    have hu : undirComp src dst S u ∈ ({C} : Finset (Finset V)) := by
      rw [← hC]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    have hv : undirComp src dst S v ∈ ({C} : Finset (Finset V)) := by
      rw [← hC]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
    simp only [Finset.mem_singleton] at hu hv
    exact (undirComp_eq_iff src dst S u v).mp (hu.trans hv.symm)
  · intro hconn
    obtain ⟨u0⟩ := ‹Nonempty V›
    rw [Finset.card_eq_one]
    refine ⟨undirComp src dst S u0, ?_⟩
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      exact (undirComp_eq_iff src dst S v u0).mpr (hconn v u0)
    · rintro rfl
      exact ⟨u0, rfl⟩

/-- Exact characterization of reachability after inserting one edge `e` into `S`. -/
lemma undirReachable_insert_iff {V E : Type} [DecidableEq E] (src dst : E → V) (S : Finset E)
    (e : E) (u v : V) :
    UndirReachable src dst (insert e S) u v ↔
      UndirReachable src dst S u v ∨
      (UndirReachable src dst S u (src e) ∧ UndirReachable src dst S (dst e) v) ∨
      (UndirReachable src dst S u (dst e) ∧ UndirReachable src dst S (src e) v) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil x => exact Or.inl (undirReachable_refl _ _ _ x)
    | @cons u' v' w' a hs hd rest ih =>
      rcases a with ⟨⟨x, hx⟩, b⟩
      by_cases hxe : x = e
      · subst hxe
        cases b
        · simp only [undirArcSrc, undirArcDst] at hs hd
          have h1 : UndirReachable src dst S u' (dst x) := hs ▸ undirReachable_refl _ _ _ _
          rcases ih with hr | ⟨hA, hB⟩ | ⟨hA, hB⟩
          · exact Or.inr (Or.inr ⟨h1, hd ▸ hr⟩)
          · exact Or.inl (hs ▸ hB)
          · exact Or.inr (Or.inr ⟨h1, hB⟩)
        · simp only [undirArcSrc, undirArcDst] at hs hd
          have h1 : UndirReachable src dst S u' (src x) := hs ▸ undirReachable_refl _ _ _ _
          rcases ih with hr | ⟨hA, hB⟩ | ⟨hA, hB⟩
          · exact Or.inr (Or.inl ⟨h1, hd ▸ hr⟩)
          · exact Or.inr (Or.inl ⟨h1, hB⟩)
          · exact Or.inl (by
              -- u' = src x, v' = dst x, hA : dst x -> dst x, hB : src x -> w' ⇒ u' -> w' in S!
              exact hs ▸ hB)
      · have hxS : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hxe
        have huv : UndirReachable src dst S u' v' := by
          cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
          · rw [← hs, ← hd]; exact undirReachable_symm (undirReachable_edge src dst hxS)
          · rw [← hs, ← hd]; exact undirReachable_edge src dst hxS
        rcases ih with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (undirReachable_trans huv hr)
        · exact Or.inr (Or.inl ⟨undirReachable_trans huv h1, h2⟩)
        · exact Or.inr (Or.inr ⟨undirReachable_trans huv h1, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact undirReachable_mono (Finset.subset_insert e S) h
    · exact undirReachable_trans (undirReachable_mono (Finset.subset_insert e S) h1)
        (undirReachable_trans (undirReachable_edge src dst (Finset.mem_insert_self e S))
          (undirReachable_mono (Finset.subset_insert e S) h2))
    · exact undirReachable_trans (undirReachable_mono (Finset.subset_insert e S) h1)
        (undirReachable_trans
          (undirReachable_symm (undirReachable_edge src dst (Finset.mem_insert_self e S)))
          (undirReachable_mono (Finset.subset_insert e S) h2))

/-- Adding one edge `e` merges `comp(src e)` and `comp(dst e)`. -/
lemma numComps_insert {V E : Type} [Fintype V] [DecidableEq E]
    (src dst : E → V) (S : Finset E) (e : E) :
    (UndirReachable src dst S (src e) (dst e) →
      numComps src dst (insert e S) = numComps src dst S) ∧
    (¬ UndirReachable src dst S (src e) (dst e) →
      numComps src dst (insert e S) + 1 = numComps src dst S) := by
  classical
  constructor
  · intro hsame
    have hcomp_eq : ∀ u : V, undirComp src dst (insert e S) u = undirComp src dst S u := by
      intro u; ext v; simp only [mem_undirComp, undirReachable_insert_iff]
      constructor
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h
        · exact undirReachable_trans h1 (undirReachable_trans hsame h2)
        · exact undirReachable_trans h1 (undirReachable_trans (undirReachable_symm hsame) h2)
      · exact Or.inl
    have hfun : undirComp src dst (insert e S) = undirComp src dst S := funext hcomp_eq
    simp only [numComps, hfun]
  · intro hdiff
    set A := Finset.univ.image (undirComp src dst S)
    set B := Finset.univ.image (undirComp src dst (insert e S))
    set Cs := undirComp src dst S (src e)
    set Cd := undirComp src dst S (dst e)
    have hCsA : Cs ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ (src e))
    have hCdA : Cd ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ (dst e))
    have hne : Cs ≠ Cd := fun h => hdiff ((undirComp_eq_iff src dst S (src e) (dst e)).mp h)
    have hU : undirComp src dst (insert e S) (src e) = Cs ∪ Cd := by
      ext v
      simp only [Cs, Cd, Finset.mem_union, mem_undirComp, undirReachable_insert_iff]
      constructor
      · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact Or.inl h
        · exact Or.inr h2
        · exact absurd h1 hdiff
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨undirReachable_refl _ _ _ _, h⟩)
    have hother : ∀ u : V, ¬ UndirReachable src dst S u (src e) →
        ¬ UndirReachable src dst S u (dst e) →
        undirComp src dst (insert e S) u = undirComp src dst S u := by
      intro u hns hnd
      ext v
      simp only [mem_undirComp, undirReachable_insert_iff]
      constructor
      · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact h
        · exact absurd h1 hns
        · exact absurd h1 hnd
      · exact Or.inl
    have hU_not_in : Cs ∪ Cd ∉ (A.erase Cs).erase Cd := by
      intro hmem
      have hA := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hA
      have hs_in : src e ∈ undirComp src dst S u := by
        rw [hu]
        exact Finset.mem_union_left _ ((mem_undirComp _ _ _ _ _).mpr (undirReachable_refl _ _ _ _))
      have hd_in : dst e ∈ undirComp src dst S u := by
        rw [hu]
        exact Finset.mem_union_right _ ((mem_undirComp _ _ _ _ _).mpr (undirReachable_refl _ _ _ _))
      exact hdiff (undirReachable_trans (undirReachable_symm ((mem_undirComp _ _ _ _ _).mp hs_in))
        ((mem_undirComp _ _ _ _ _).mp hd_in))
    have hBeq : B = insert (Cs ∪ Cd) ((A.erase Cs).erase Cd) := by
      ext X
      simp only [B, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, rfl⟩
        by_cases hus : UndirReachable src dst S u (src e)
        · left
          rw [← hU]
          exact (undirComp_eq_iff src dst (insert e S) u (src e)).mpr
            (undirReachable_mono (Finset.subset_insert e S) hus)
        · by_cases hud : UndirReachable src dst S u (dst e)
          · left
            rw [← hU]
            exact (undirComp_eq_iff src dst (insert e S) u (src e)).mpr
              (undirReachable_trans (undirReachable_mono (Finset.subset_insert e S) hud)
                (undirReachable_symm (undirReachable_edge src dst (Finset.mem_insert_self e S))))
          · right
            rw [hother u hus hud]
            refine ⟨fun h => hud ((undirComp_eq_iff src dst S u (dst e)).mp h),
              fun h => hus ((undirComp_eq_iff src dst S u (src e)).mp h), ?_⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      · rintro (rfl | ⟨hXd, hXs, hXA⟩)
        · exact ⟨src e, hU⟩
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hXA
          have hus : ¬ UndirReachable src dst S u (src e) :=
            fun h => hXs ((undirComp_eq_iff src dst S u (src e)).mpr h)
          have hud : ¬ UndirReachable src dst S u (dst e) :=
            fun h => hXd ((undirComp_eq_iff src dst S u (dst e)).mpr h)
          exact ⟨u, hother u hus hud⟩
    have hcardB : B.card = ((A.erase Cs).erase Cd).card + 1 := by
      rw [hBeq, Finset.card_insert_of_notMem hU_not_in]
    have hcardE1 : (A.erase Cs).card + 1 = A.card := by
      rw [Finset.card_erase_of_mem hCsA]; have := Finset.card_pos.mpr ⟨Cs, hCsA⟩; omega
    have hCd_in_e : Cd ∈ A.erase Cs := Finset.mem_erase.mpr ⟨hne.symm, hCdA⟩
    have hcardE2 : ((A.erase Cs).erase Cd).card + 1 = (A.erase Cs).card := by
      rw [Finset.card_erase_of_mem hCd_in_e]
      have := Finset.card_pos.mpr ⟨Cd, hCd_in_e⟩; omega
    change B.card + 1 = A.card
    omega

lemma card_le_numComps_add_card {V E : Type} [Fintype V] [DecidableEq E]
    (src dst : E → V) (S : Finset E) :
    Fintype.card V ≤ numComps src dst S + S.card := by
  induction S using Finset.induction with
  | empty => simp [numComps_empty]
  | @insert e S hnot ih =>
    rw [Finset.card_insert_of_notMem hnot]
    by_cases hr : UndirReachable src dst S (src e) (dst e)
    · rw [(numComps_insert src dst S e).1 hr]; omega
    · have hdrop := (numComps_insert src dst S e).2 hr; omega

/-! ### 2. Greedy Forest Extension and Spanning Trees -/

/-- Greedy forest extension: given a forest `F ⊆ H` (`numComps F + F.card = |V|`) inside a
connected edge set `H`, there exists a spanning tree `T` with `F ⊆ T ⊆ H`, connected, and
`T.card + 1 = |V|`. -/
theorem exists_spanningTree_between {V E : Type} [Fintype V] [Nonempty V] [DecidableEq E]
    (src dst : E → V) {F H : Finset E} (hFH : F ⊆ H)
    (hforest : numComps src dst F + F.card = Fintype.card V)
    (hconn : UndirConnected src dst H) :
    ∃ T : Finset E, F ⊆ T ∧ T ⊆ H ∧ UndirConnected src dst T ∧ T.card + 1 = Fintype.card V := by
  suffices ∀ k : ℕ, ∀ F : Finset E, F ⊆ H →
      numComps src dst F + F.card = Fintype.card V → numComps src dst F ≤ k + 1 →
      ∃ T : Finset E, F ⊆ T ∧ T ⊆ H ∧ UndirConnected src dst T ∧ T.card + 1 = Fintype.card V from
    this (numComps src dst F) F hFH hforest (by omega)
  intro k
  induction k with
  | zero =>
    intro F hFH hfor hle
    have hpos : 1 ≤ numComps src dst F := by
      classical
      obtain ⟨v0⟩ := ‹Nonempty V›
      exact Finset.card_pos.mpr ⟨undirComp src dst F v0,
        Finset.mem_image_of_mem _ (Finset.mem_univ v0)⟩
    have h1 : numComps src dst F = 1 := by omega
    exact ⟨F, Finset.Subset.rfl, hFH, (numComps_eq_one_iff src dst F).mp h1, by omega⟩
  | succ k ih =>
    intro F hFH hfor hle
    by_cases h1 : numComps src dst F = 1
    · exact ⟨F, Finset.Subset.rfl, hFH, (numComps_eq_one_iff src dst F).mp h1, by omega⟩
    · have hnotconn : ¬ UndirConnected src dst F :=
        fun hc => h1 ((numComps_eq_one_iff src dst F).mpr hc)
      unfold UndirConnected at hnotconn
      push Not at hnotconn
      obtain ⟨u, v, huv_not⟩ := hnotconn
      obtain ⟨p⟩ := hconn u v
      have hcross : ∃ e ∈ H, ¬ UndirReachable src dst F (src e) (dst e) := by
        revert huv_not
        induction p with
        | nil x => intro h; exact absurd (undirReachable_refl _ _ _ x) h
        | @cons u' v' w' a hs hd rest ihp =>
          intro huv_not
          rcases a with ⟨⟨e, heH⟩, b⟩
          by_cases hreach_uv : UndirReachable src dst F u' v'
          · exact ihp (fun hr => huv_not (undirReachable_trans hreach_uv hr))
          · refine ⟨e, heH, fun hsd => hreach_uv ?_⟩
            cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
            · rw [← hs, ← hd]; exact undirReachable_symm hsd
            · rw [← hs, ← hd]; exact hsd
      obtain ⟨e, heH, hediff⟩ := hcross
      have he_not_F : e ∉ F := fun heF => hediff (undirReachable_edge src dst heF)
      have hdrop := (numComps_insert src dst F e).2 hediff
      have hfor' : numComps src dst (insert e F) + (insert e F).card = Fintype.card V := by
        rw [Finset.card_insert_of_notMem he_not_F]; omega
      obtain ⟨T, hFT, hTH, hTconn, hTcard⟩ := ih (insert e F) (Finset.insert_subset heH hFH)
        hfor' (by omega)
      exact ⟨T, (Finset.subset_insert e F).trans hFT, hTH, hTconn, hTcard⟩

/-- Deleting any edge `e` from a spanning tree `T` disconnects `src e` from `dst e` and splits
every vertex into the `src e`-component or the `dst e`-component. -/
lemma spanningTree_erase_cut {V E : Type} [Fintype V] [Nonempty V] [DecidableEq E]
    (src dst : E → V) {T : Finset E}
    (hconn : UndirConnected src dst T) (hcard : T.card + 1 = Fintype.card V)
    {e : E} (he : e ∈ T) :
    ¬ UndirReachable src dst (T.erase e) (src e) (dst e) ∧
    ∀ v : V, UndirReachable src dst (T.erase e) v (src e) ∨
             UndirReachable src dst (T.erase e) v (dst e) := by
  have hT_eq : insert e (T.erase e) = T := Finset.insert_erase he
  have h1 : numComps src dst T = 1 := (numComps_eq_one_iff src dst T).mpr hconn
  have he_card : (T.erase e).card + 1 = T.card := by
    rw [Finset.card_erase_of_mem he]; have := Finset.card_pos.mpr ⟨e, he⟩; omega
  have hge2 : 2 ≤ numComps src dst (T.erase e) := by
    have := card_le_numComps_add_card src dst (T.erase e)
    omega
  have hnot : ¬ UndirReachable src dst (T.erase e) (src e) (dst e) := by
    intro hr
    have heq := (numComps_insert src dst (T.erase e) e).1 hr
    rw [hT_eq, h1] at heq
    omega
  refine ⟨hnot, fun v => ?_⟩
  have hreach := hconn v (src e)
  rw [← hT_eq, undirReachable_insert_iff] at hreach
  rcases hreach with h | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h
  · exact Or.inl h1
  · exact Or.inr h1

/-! ### 3. Tree-Cut Flows and Feasibility of `treeFlowEst` -/

private lemma fin_sum_sub_telescope {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ r : Fin n, (f r.castSucc - f r.succ)) = f 0 - f (Fin.last n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun k : Fin (m + 1) => f k.castSucc)
    have hstep : (∑ r : Fin m, (f r.castSucc.castSucc - f r.castSucc.succ)) =
        f 0 - f (Fin.last m).castSucc := by
      have h0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
      rw [h0] at hih
      rw [← hih]
      exact Finset.sum_congr rfl fun r _ => rfl
    have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [hstep, hlast_succ]
    ring

/-- Lift an undirected walk inside a spanning tree `T ⊆ G.Edge` to the full graph `G`. -/
def liftTreeWalk {n : ℕ} {G : SpanGraph n} {T : Finset G.Edge} {u v : Fin (n + 1)}
    (q : DirWalk
      (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
      (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) u v) :
    DirWalk
      (undirArcSrc (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2))
      (undirArcDst (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2)) u v :=
  q.mapArcs (fun a => (a.1.1, a.2))
    (fun a => by rcases a with ⟨x, b⟩; cases b <;> rfl)
    (fun a => by rcases a with ⟨x, b⟩; cases b <;> rfl)

private lemma undirWalkFlow_liftTreeWalk_cons_true {n : ℕ} {G : SpanGraph n} {T : Finset G.Edge}
    {u v w : Fin (n + 1)} (x : T)
    (hs : undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2) (x, true) = u)
    (hd : undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2) (x, true) = v)
    (rest : DirWalk
      (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
      (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) v w) (e : G.Edge) :
    undirWalkFlow (liftTreeWalk (DirWalk.cons (x, true) hs hd rest)) e =
      (if e = x.1 then (1 : ℝ) else 0) + undirWalkFlow (liftTreeWalk rest) e := rfl

private lemma undirWalkFlow_liftTreeWalk_cons_false {n : ℕ} {G : SpanGraph n} {T : Finset G.Edge}
    {u v w : Fin (n + 1)} (x : T)
    (hs : undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2) (x, false) = u)
    (hd : undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2) (x, false) = v)
    (rest : DirWalk
      (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
      (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) v w) (e : G.Edge) :
    undirWalkFlow (liftTreeWalk (DirWalk.cons (x, false) hs hd rest)) e =
      (if e = x.1 then (-1 : ℝ) else 0) + undirWalkFlow (liftTreeWalk rest) e := rfl

/-- In a spanning tree `T`, if `p` is a simple undirected walk from `u` to `v` in `T`, then
`treeFlow G T u v` equals `undirWalkFlow p` pointwise (in `ℝ`), and its support is `treePathEdges`. -/
lemma treeFlow_eq_simple_walkFlow {n : ℕ} (G : SpanGraph n) {T : Finset G.Edge}
    (hT : IsFYSpanningTree G T) (u v : Fin (n + 1))
    (p : DirWalk
      (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
      (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) u v)
    (hnd : p.support.Nodup) :
    (∀ e : G.Edge, (treeFlow G T u v e : ℝ) = undirWalkFlow (liftTreeWalk p) e) ∧
    (∀ e : G.Edge, |((treeFlow G T u v e : ℝ))| = if e ∈ treePathEdges G T u v then 1 else 0) := by
  have hcard : T.card + 1 = Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]; exact congrArg (· + 1) hT.2.2
  have walk_avoids : ∀ {x y : Fin (n + 1)}
      (q : DirWalk
        (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
        (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) x y)
      (e : G.Edge), (∀ a ∈ q.arcs, a.1.1 ≠ e) →
      UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) x y := by
    intro x y q e hav
    induction q with
    | nil z => exact undirReachable_refl _ _ _ z
    | @cons x₁ y₁ z₁ a hs hd rest ih =>
      rcases a with ⟨⟨e0, he0T⟩, b⟩
      have ha_ne : e0 ≠ e := hav (⟨e0, he0T⟩, b) List.mem_cons_self
      have ha_mem : e0 ∈ T.erase e := Finset.mem_erase.mpr ⟨ha_ne, he0T⟩
      have hstep : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
          (T.erase e) x₁ y₁ := by
        cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
        · rw [← hs, ← hd]; exact undirReachable_symm (undirReachable_edge _ _ ha_mem)
        · rw [← hs, ← hd]; exact undirReachable_edge _ _ ha_mem
      exact undirReachable_trans hstep (ih fun b' hb' => hav b' (List.mem_cons_of_mem _ hb'))
  have flow_zero_of_avoids : ∀ {x y : Fin (n + 1)}
      (q : DirWalk
        (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
        (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) x y)
      (e : G.Edge), (∀ a ∈ q.arcs, a.1.1 ≠ e) →
      undirWalkFlow (liftTreeWalk q) e = 0 := by
    intro x y q e hav
    induction q with
    | nil _ => rfl
    | cons a hs hd rest ih =>
      have hne : e ≠ a.1.1 := (hav a List.mem_cons_self).symm
      have hrest := ih fun b hb => hav b (List.mem_cons_of_mem _ hb)
      rcases a with ⟨x, b⟩
      cases b
      · rw [undirWalkFlow_liftTreeWalk_cons_false, if_neg hne, zero_add, hrest]
      · rw [undirWalkFlow_liftTreeWalk_cons_true, if_neg hne, zero_add, hrest]
  have nodup_unique_edge : ∀ {x y : Fin (n + 1)}
      (q : DirWalk
        (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
        (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) x y)
      (_ : q.support.Nodup) (e : G.Edge),
      (∃ a ∈ q.arcs, a.1.1 = e) →
      (UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) x e.1.1 ∧
        UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) y e.1.2 ∧
        undirWalkFlow (liftTreeWalk q) e = 1) ∨
      (UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) x e.1.2 ∧
        UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2) (T.erase e) y e.1.1 ∧
        undirWalkFlow (liftTreeWalk q) e = -1) := by
    intro x y q hqnd e hex
    induction q with
    | nil _ => rcases hex with ⟨_, hm, _⟩; simp [DirWalk.arcs] at hm
    | @cons x₁ y₁ z₁ a hs hd rest ih =>
      simp only [DirWalk.support, List.nodup_cons] at hqnd
      rcases a with ⟨⟨e0, he0T⟩, b⟩
      by_cases heq : e0 = e
      · subst heq
        have hrest_avoids : ∀ c ∈ rest.arcs, c.1.1 ≠ e0 := by
          intro c hc hce
          have hmem_both : ∀ {s t : Fin (n + 1)}
              (w : DirWalk
                (undirArcSrc (fun e : T => e.1.1.1) (fun e : T => e.1.1.2))
                (undirArcDst (fun e : T => e.1.1.1) (fun e : T => e.1.1.2)) s t)
              (c' : T × Bool), c' ∈ w.arcs → c'.1.1.1.1 ∈ w.support ∧ c'.1.1.1.2 ∈ w.support := by
            intro s t w c' hc'
            induction w with
            | nil _ => simp [DirWalk.arcs] at hc'
            | @cons s₁ t₁ r₁ d hs' hd' w' ihw =>
              simp only [DirWalk.arcs, List.mem_cons] at hc'
              rcases hc' with rfl | htail
              · rcases c' with ⟨⟨d0, _⟩, db⟩
                cases db <;> simp only [undirArcSrc, undirArcDst] at hs' hd'
                · rw [hs', hd']
                  exact ⟨List.mem_cons_of_mem _ w'.mem_support_start, List.mem_cons_self⟩
                · rw [hs', hd']
                  exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ w'.mem_support_start⟩
              · obtain ⟨h1, h2⟩ := ihw htail
                exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
          obtain ⟨h1, h2⟩ := hmem_both rest c hc
          rw [hce] at h1 h2
          cases b <;> simp only [undirArcSrc] at hs
          · exact hqnd.1 (hs ▸ h2)
          · exact hqnd.1 (hs ▸ h1)
        have hreach_rest := walk_avoids rest e0 hrest_avoids
        have hflow_rest := flow_zero_of_avoids rest e0 hrest_avoids
        cases b
        · refine Or.inr ⟨?_, ?_, ?_⟩
          · simp only [undirArcSrc] at hs; exact hs ▸ undirReachable_refl _ _ _ _
          · simp only [undirArcDst] at hd; exact undirReachable_symm (hd ▸ hreach_rest)
          · rw [undirWalkFlow_liftTreeWalk_cons_false, if_pos rfl, hflow_rest, add_zero]
        · refine Or.inl ⟨?_, ?_, ?_⟩
          · simp only [undirArcSrc] at hs; exact hs ▸ undirReachable_refl _ _ _ _
          · simp only [undirArcDst] at hd; exact undirReachable_symm (hd ▸ hreach_rest)
          · rw [undirWalkFlow_liftTreeWalk_cons_true, if_pos rfl, hflow_rest, add_zero]
      · have hex_rest : ∃ c ∈ rest.arcs, c.1.1 = e := by
          rcases hex with ⟨c, hc, hce⟩
          simp only [DirWalk.arcs, List.mem_cons] at hc
          rcases hc with rfl | htail
          · exact absurd hce heq
          · exact ⟨c, htail, hce⟩
        have hstep : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) x₁ y₁ := by
          have hmem : e0 ∈ T.erase e := Finset.mem_erase.mpr ⟨heq, he0T⟩
          cases b <;> simp only [undirArcSrc, undirArcDst] at hs hd
          · rw [← hs, ← hd]; exact undirReachable_symm (undirReachable_edge _ _ hmem)
          · rw [← hs, ← hd]; exact undirReachable_edge _ _ hmem
        have hne : e ≠ e0 := Ne.symm heq
        rcases ih hqnd.2 hex_rest with ⟨hr1, hr2, hfl⟩ | ⟨hr1, hr2, hfl⟩
        · refine Or.inl ⟨undirReachable_trans hstep hr1, hr2, ?_⟩
          cases b
          · rw [undirWalkFlow_liftTreeWalk_cons_false, if_neg hne, zero_add, hfl]
          · rw [undirWalkFlow_liftTreeWalk_cons_true, if_neg hne, zero_add, hfl]
        · refine Or.inr ⟨undirReachable_trans hstep hr1, hr2, ?_⟩
          cases b
          · rw [undirWalkFlow_liftTreeWalk_cons_false, if_neg hne, zero_add, hfl]
          · rw [undirWalkFlow_liftTreeWalk_cons_true, if_neg hne, zero_add, hfl]
  have hmain : ∀ e : G.Edge,
      ((treeFlow G T u v e : ℝ) = undirWalkFlow (liftTreeWalk p) e) ∧
      (|((treeFlow G T u v e : ℝ))| = if e ∈ treePathEdges G T u v then 1 else 0) := by
    intro e
    by_cases heT : e ∈ T
    · obtain ⟨hcut_not, _⟩ := spanningTree_erase_cut (fun x : G.Edge => x.1.1)
        (fun x : G.Edge => x.1.2) hT.2.1 hcard heT
      by_cases hex : ∃ a ∈ p.arcs, a.1.1 = e
      · rcases nodup_unique_edge p hnd e hex with ⟨hu1, hv2, hfl⟩ | ⟨hu2, hv1, hfl⟩
        · have hnot_uv : ¬ UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) u v := fun huv =>
            hcut_not (undirReachable_trans (undirReachable_symm hu1) (undirReachable_trans huv hv2))
          have htf : treeFlow G T u v e = 1 := by classical simp [treeFlow, heT, hu1, hv2]
          have hmem : e ∈ treePathEdges G T u v := by classical simp [treePathEdges, heT, hnot_uv]
          rw [htf, hfl]; simp [hmem]
        · have hnot_uv : ¬ UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) u v := fun huv =>
            hcut_not (undirReachable_trans (undirReachable_symm hv1)
              (undirReachable_trans (undirReachable_symm huv) hu2))
          have hnot_fwd : ¬ (UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) u e.1.1 ∧
              UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) v e.1.2) := fun ⟨h1, _⟩ =>
            hcut_not (undirReachable_trans (undirReachable_symm h1) hu2)
          have htf : treeFlow G T u v e = -1 := by
            classical simp [treeFlow, heT, hnot_fwd, hu2, hv1]
          have hmem : e ∈ treePathEdges G T u v := by classical simp [treePathEdges, heT, hnot_uv]
          rw [htf, hfl]; simp [hmem]
      · push Not at hex
        have huv : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) u v := walk_avoids p e hex
        have hfl := flow_zero_of_avoids p e hex
        have hnot1 : ¬ (UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) u e.1.1 ∧
            UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) v e.1.2) := fun ⟨h1, h2⟩ =>
          hcut_not (undirReachable_trans (undirReachable_symm h1) (undirReachable_trans huv h2))
        have hnot2 : ¬ (UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) u e.1.2 ∧
            UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) v e.1.1) := fun ⟨h1, h2⟩ =>
          hcut_not (undirReachable_trans (undirReachable_symm h2)
            (undirReachable_trans (undirReachable_symm huv) h1))
        have htf : treeFlow G T u v e = 0 := by classical simp [treeFlow, heT, hnot1, hnot2]
        have hnotmem : e ∉ treePathEdges G T u v := by classical simp [treePathEdges, heT, huv]
        rw [htf, hfl]; simp [hnotmem]
    · have hav : ∀ a ∈ p.arcs, a.1.1 ≠ e := fun a _ h => heT (h ▸ a.1.2)
      have hfl := flow_zero_of_avoids p e hav
      have htf : treeFlow G T u v e = 0 := by classical simp [treeFlow, heT]
      have hnotmem : e ∉ treePathEdges G T u v := by classical simp [treePathEdges, heT]
      rw [htf, hfl]; simp [hnotmem]
  exact ⟨fun e => (hmain e).1, fun e => (hmain e).2⟩

/-- Every spanning tree `T ∈ T_FY(G)` yields a feasible integer conserved estimator `treeFlowEst`
with coefficients in `{-1, 0, 1}` and exact max error `treeCost`. -/
theorem treeFlowEst_feasible {n : ℕ} (hn : 1 ≤ n) (G : SpanGraph n) {T : Finset G.Edge}
    (hT : IsFYSpanningTree G T) (ε : G.Edge → ℝ) :
    (∀ r : Fin n, IsUnitFlow G r.castSucc r.succ (fun e => (treeFlowEst G T r e : ℝ))) ∧
    (∀ e : G.Edge, (∑ r : Fin n, (treeFlowEst G T r e : ℝ)) = if e = G.eFY then 1 else 0) ∧
    (∀ (r : Fin n) (e : G.Edge), treeFlowEst G T r e ∈ ({-1, 0, 1} : Set ℤ)) ∧
    maxRowErr (by omega) ε (fun r e => (treeFlowEst G T r e : ℝ)) =
      treeCost G ε (by omega) T := by
  have hcard : T.card + 1 = Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]; exact congrArg (· + 1) hT.2.2
  have hunit : ∀ r : Fin n,
      IsUnitFlow G r.castSucc r.succ (fun e => (treeFlowEst G T r e : ℝ)) ∧
      weightedL1 ε (fun e => (treeFlowEst G T r e : ℝ)) =
        ∑ e ∈ treePathEdges G T r.castSucc r.succ, ε e := by
    intro r
    obtain ⟨p0⟩ := hT.2.1 r.castSucc r.succ
    obtain ⟨p, hnd, _⟩ := p0.exists_simple_le_weight (fun _ => (0 : ℝ))
      (undir_noNegCycle (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
        (fun _ => (0 : ℝ)) (fun _ => le_rfl) T)
    obtain ⟨hfl, habs⟩ := treeFlow_eq_simple_walkFlow G hT r.castSucc r.succ p hnd
    refine ⟨?_, ?_⟩
    · have hu := undirWalkFlow_isUnitFlow (liftTreeWalk p)
      have heq : (fun e => (treeFlowEst G T r e : ℝ)) = undirWalkFlow (liftTreeWalk p) :=
        funext hfl
      rw [heq]; exact hu
    · unfold weightedL1
      simp_rw [treeFlowEst, habs]
      have hsimp : ∀ e : G.Edge,
          ε e * (if e ∈ treePathEdges G T r.castSucc r.succ then (1 : ℝ) else 0) =
          if e ∈ treePathEdges G T r.castSucc r.succ then ε e else 0 := by
        intro e; split_ifs <;> ring
      simp_rw [hsimp, Finset.sum_ite_mem, Finset.univ_inter]
  have hcons : ∀ e : G.Edge,
      (∑ r : Fin n, (treeFlowEst G T r e : ℝ)) = if e = G.eFY then 1 else 0 := by
    intro e
    by_cases heT : e ∈ T
    · obtain ⟨hcut_not, hcut_all⟩ := spanningTree_erase_cut (fun x : G.Edge => x.1.1)
        (fun x : G.Edge => x.1.2) hT.2.1 hcard heT
      let ind : Fin (n + 1) → ℝ := fun v =>
        open Classical in
        if UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) v e.1.1 then 1 else 0
      have hterm : ∀ r : Fin n, (treeFlowEst G T r e : ℝ) = ind r.castSucc - ind r.succ := by
        intro r
        classical
        have h1 := hcut_all r.castSucc
        have h2 := hcut_all r.succ
        by_cases hr1 : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) r.castSucc e.1.1 <;>
        by_cases hr2 : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) r.succ e.1.1
        · have hnot2 : ¬ UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) r.succ e.1.2 := fun h =>
            hcut_not (undirReachable_trans (undirReachable_symm hr2) h)
          have hnot1 : ¬ UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) r.castSucc e.1.2 := fun h =>
            hcut_not (undirReachable_trans (undirReachable_symm hr1) h)
          simp [treeFlowEst, treeFlow, ind, heT, hr1, hr2, hnot1, hnot2]
        · have hr2d : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) r.succ e.1.2 := h2.resolve_left hr2
          simp [treeFlowEst, treeFlow, ind, heT, hr1, hr2, hr2d]
        · have hr1d : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) r.castSucc e.1.2 := h1.resolve_left hr1
          simp [treeFlowEst, treeFlow, ind, heT, hr1, hr2, hr1d]
        · have hr1d : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) r.castSucc e.1.2 := h1.resolve_left hr1
          have hr2d : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
              (T.erase e) r.succ e.1.2 := h2.resolve_left hr2
          simp [treeFlowEst, treeFlow, ind, heT, hr1, hr2, hr1d, hr2d]
      simp_rw [hterm]
      rw [fin_sum_sub_telescope ind]
      by_cases heFY : e = G.eFY
      · subst heFY
        have h0 : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase G.eFY) 0 G.eFY.1.1 := undirReachable_refl _ _ _ _
        have hn' : ¬ UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase G.eFY) (Fin.last n) G.eFY.1.1 := fun h => hcut_not (undirReachable_symm h)
        classical simp [ind, h0, hn']
      · have hfy_mem : G.eFY ∈ T.erase e := Finset.mem_erase.mpr ⟨Ne.symm heFY, hT.1⟩
        have h0n : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) 0 (Fin.last n) := undirReachable_edge _ _ hfy_mem
        have hiff : UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) 0 e.1.1 ↔
            UndirReachable (fun x : G.Edge => x.1.1) (fun x : G.Edge => x.1.2)
            (T.erase e) (Fin.last n) e.1.1 :=
          ⟨fun h => undirReachable_trans (undirReachable_symm h0n) h,
           fun h => undirReachable_trans h0n h⟩
        classical simp [ind, heFY, hiff]
    · have hne : e ≠ G.eFY := fun h => heT (h ▸ hT.1)
      have h0 : ∀ r : Fin n, treeFlowEst G T r e = 0 := by
        intro r; classical simp [treeFlowEst, treeFlow, heT]
      simp [h0, hne]
  have hval : ∀ (r : Fin n) (e : G.Edge), treeFlowEst G T r e ∈ ({-1, 0, 1} : Set ℤ) := by
    intro r e; classical unfold treeFlowEst treeFlow; split_ifs <;> simp
  have hmax : maxRowErr (by omega) ε (fun r e => (treeFlowEst G T r e : ℝ)) =
      treeCost G ε (by omega) T := by
    unfold maxRowErr treeCost
    congr 1; ext r; exact (hunit r).2
  exact ⟨fun r => (hunit r).1, hcons, hval, hmax⟩

/-- Every connected span graph `G` admits a spanning tree `T ∈ T_FY(G)` containing `eFY`. -/
theorem exists_fySpanningTree {n : ℕ} (_hn : 1 ≤ n) (G : SpanGraph n) (hconn : G.IsConnected) :
    ∃ T : Finset G.Edge, IsFYSpanningTree G T := by
  have hfor : numComps (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) {G.eFY} +
      ({G.eFY} : Finset G.Edge).card = Fintype.card (Fin (n + 1)) := by
    have hne : ¬ UndirReachable (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ∅
        G.eFY.1.1 G.eFY.1.2 := by
      rintro ⟨p⟩
      have hlt : G.eFY.1.1 ≠ G.eFY.1.2 := ne_of_lt (G.src_lt_dst G.eFY.1 G.eFY.2)
      generalize h1 : G.eFY.1.1 = u at p hlt
      generalize h2 : G.eFY.1.2 = v at p hlt
      cases p with
      | nil _ => exact hlt rfl
      | cons a _ _ _ => exact absurd a.1.2 (Finset.notMem_empty _)
    have hdrop := (numComps_insert (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2) ∅ G.eFY).2 hne
    have hins : insert G.eFY (∅ : Finset G.Edge) = {G.eFY} := by simp
    rw [hins, numComps_empty] at hdrop
    rw [Finset.card_singleton]
    exact hdrop
  obtain ⟨T, hsub, _, hTconn, hTcard⟩ := exists_spanningTree_between
    (fun e : G.Edge => e.1.1) (fun e : G.Edge => e.1.2)
    (Finset.subset_univ {G.eFY}) hfor hconn
  rw [Fintype.card_fin] at hTcard
  exact ⟨T, hsub (Finset.mem_singleton_self G.eFY), hTconn, by omega⟩

end IntervalFlowRoundingGap
