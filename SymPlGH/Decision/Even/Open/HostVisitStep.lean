module

public import SymPlGH.Decision.Even.Open.HostVisit

/-!
# The host visit between two frames

Theorem 14.10 (`Σ_w j^W_{yw} Tr(Q_w D) = Tr_C(Q_y Γ_W(D))`; the transferred host visit is
expanded down to its leaves by Lemma 14.7), on the open state: the stack of strips (word `W`) on the stem of
a corner `Q` of a black face (name `kb`) leaves the stem, which becomes bare, and visits every other leaf of the face
in host order. A fringe is replayed (the strip of `W` at its root); a corner gets a strip on its stem, in the root tree
of its vertex, its name kept (the new colour of the name is the colour of the corner, the old colour is summed inside
the tree); consecutive visits are joined by cups in the white faces between them; the first and the last visit take
the two sides of the old stack.

* `sumVars_base_off`, `sumVars_surgery_names`: sums over names, the base outside the names, and the surgery of a
  value at a list of corner names summed on both sides.
* `HostVisitStep`, `HostVisitStep.value_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Sums over names -/

/-- A sum over the names `N` reads its base only outside `N`. -/
theorem sumVars_base_off (range : ℕ → ℕ) (F : (ℕ → ℕ) → ℂ) :
    ∀ (N : List ℕ) (b₁ b₂ : ℕ → ℕ), (∀ n, n ∉ N → b₁ n = b₂ n) → sumVars range N F b₁ = sumVars range N F b₂
  | [], b₁, b₂, h => by
      have : b₁ = b₂ := funext fun n => h n (List.not_mem_nil)
      rw [this]
  | n :: N, b₁, b₂, h => by
      simp only [sumVars]
      refine Finset.sum_congr rfl fun a _ => sumVars_base_off range F N _ _ fun m hm => ?_
      by_cases e : m = n
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact h m fun hm' => (List.mem_cons.mp hm').elim e hm

/-- **The surgery of a value at a list of corner names summed on both sides**: new legs enter the sum, when at every
visited assignment of the other names the sum over the colours of the names `G` of the old integrand equals the sum
over the colours of `G` of the sum over the indices of the new legs of the new integrand. -/
theorem sumVars_surgery_names (q : ℕ) (ldim ldim' : ℕ → ℕ) (corners legs new G rest : List ℕ)
    (hperm : corners.Perm (G ++ rest)) (hnd : corners.Nodup) (hld : ∀ n ∈ legs, ldim' n = ldim n)
    (I I' : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) (base lbase : ℕ → ℕ)
    (hpt : ∀ κ ℓ, Visits (fun _ => q) rest base κ → Visits ldim legs lbase ℓ →
      sumVars (fun _ => q) G (fun κ₁ => I κ₁ ℓ) κ =
        sumVars (fun _ => q) G (fun κ₁ => sumVars ldim' new (I' κ₁) ℓ) κ) :
    sumVars (fun _ => q) corners (fun κ => sumVars ldim legs (I κ) lbase) base =
      sumVars (fun _ => q) corners (fun κ => sumVars ldim' (legs ++ new) (I' κ) lbase) base := by
  have hnd' : (G ++ rest).Nodup := hperm.nodup_iff.mp hnd
  rw [sumVars_perm _ hperm hnd, sumVars_perm _ hperm hnd, sumVars_append, sumVars_append,
    sumVars_disjoint_comm _ G rest hnd', sumVars_disjoint_comm _ G rest hnd']
  refine sumVars_congr_on _ rest _ _ base fun κ hκ => ?_
  conv_lhs => rw [sumVars_sumVars_comm]
  simp only [sumVars_append]
  conv_rhs => rw [sumVars_sumVars_comm]
  rw [sumVars_congr_range ldim' ldim legs hld]
  exact sumVars_congr_on _ legs _ _ lbase fun ℓ hℓ => hpt κ ℓ hκ hℓ

/-! ### The leaves read the colours only at their corner names -/

/-- The product of the leaf matrices depends only on the colours at the corner names. -/
theorem leaves_prod_congr {Kt : OpenKit} (ℓ : ℕ → ℕ) :
    ∀ (hs : List (HLeaf × (List ℕ × List ℕ))) {κa κb : ℕ → ℕ},
      (∀ h ∈ hs, ∀ s f, h.1 = .fringe s f → f.leaves = []) →
      (∀ k ∈ HLeaf.cornerNames (hs.map Prod.fst), κa k = κb k) →
        (hs.map fun h => h.1.mat Kt κa ℓ).prod = (hs.map fun h => h.1.mat Kt κb ℓ).prod
  | [], _, _, _, _ => rfl
  | (h₁, xy) :: hs, κa, κb, hl, e => by
      simp only [List.map_cons, List.prod_cons]
      have e₂ : ∀ k ∈ HLeaf.cornerNames (hs.map Prod.fst), κa k = κb k := fun k hk => e k (by
        cases h₁ <;> simp [HLeaf.cornerNames, hk])
      rw [leaves_prod_congr ℓ hs (fun h' hh => hl h' (List.mem_cons_of_mem _ hh)) e₂]
      congr 1
      cases h₁ with
      | fringe s f =>
          simp only [HLeaf.mat]
          congr 1
          funext x
          exact CTree.val_colours_of_leaves_nil _ (hl _ List.mem_cons_self s f rfl) _ _ _ _
      | corner k s =>
          simp only [HLeaf.mat]
          rw [e k (by simp [HLeaf.cornerNames])]

/-- The blocks of the corners read the old colours only at the corner names. -/
theorem cornerBlocks_congr_old {Kt : OpenKit} (W : Word) (κ₂ ℓ : ℕ → ℕ) :
    ∀ (hs : List (HLeaf × (List ℕ × List ℕ))) {κa κb : ℕ → ℕ},
      (∀ k ∈ HLeaf.cornerNames (hs.map Prod.fst), κa k = κb k) →
        cornerBlocks Kt W hs κ₂ κa ℓ = cornerBlocks Kt W hs κ₂ κb ℓ
  | [], _, _, _ => rfl
  | (.fringe _ _, _) :: hs, _, _, h => by
      simp only [cornerBlocks]
      exact cornerBlocks_congr_old W κ₂ ℓ hs fun k hk => h k (by simpa [HLeaf.cornerNames] using hk)
  | (.corner k s, xy) :: hs, _, _, h => by
      simp only [cornerBlocks]
      rw [h k (by simp [HLeaf.cornerNames]),
        cornerBlocks_congr_old W κ₂ ℓ hs fun k' hk' => h k' (by simp [HLeaf.cornerNames, hk'])]

/-! ### A host visit between two frames -/

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- **A host visit between two frames** (for Theorem 14.10): the stack of strips with word `W` on the stem of the
corner `Q` with name `kb` of a black face (shore `R`) moves onto the other leaves of the face, listed with the sides of
their visits in `hs` (host order, from the leaf after the corner): the first visit enters on the first sides of the
stack, the last leaves on its second sides, and consecutive visits are joined by cups at the new names
`visitLegs (visitNames hs)`. The vertex trees are described through `Ψ`, the product of the root trees with the stack
removed, at colours of the corners below `Kt.q`: before the step it reads the corner `kb` through the stack (`bent`);
after it, the visited corners read their old colours through the strips of their visits (`tree`). `Rh` is the product
of the other hosts. -/
structure HostVisitStep (Kt : OpenKit) (W : Word) (fr fr' : Frame D) where
  hs : List (HLeaf × (List ℕ × List ℕ))
  kb : ℕ
  rest : List ℕ
  Ψ : (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  Rh : (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  cornersPerm : fr.corners.Perm ((HLeaf.cornerNames (hs.map Prod.fst) ++ [kb]) ++ rest)
  cornersNodup : fr.corners.Nodup
  corners' : fr'.corners = fr.corners
  legs' : fr'.legs = fr.legs ++ visitLegs (visitNames hs)
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  ne : hs ≠ []
  legsNodup : (visitLegs (visitNames hs)).Nodup
  ends : ∀ m ∈ visitLegs (visitNames hs),
    m ∉ ((visitNames hs).headD ([], [])).1 ∧ m ∉ ((visitNames hs).getLastD ([], [])).2
  dims : ∀ h ∈ hs, h.2.1.map (fun m => (fr'.ltr m).1) = (W.map Prod.fst).reverse ∧
    h.2.2.map (fun m => (fr'.ltr m).1) = W.map Prod.fst
  sides_old : ∀ h ∈ hs, ∀ m, m ∈ h.2.1 ∨ m ∈ h.2.2 → m ∉ visitLegs (visitNames hs) → m ∈ fr.legs
  fringes_ok : ∀ h ∈ hs, ∀ s f, h.1 = .fringe s f → f.leaves = [] ∧ ∀ m ∈ f.legs, m ∉ visitLegs (visitNames hs)
  bent : ∀ κ ℓ : ℕ → ℕ, (∀ k ∈ fr.corners, κ k < Kt.q) →
    fr.vertexProd Kt κ ℓ = ∑ y : Fin Kt.q, Ψ (Function.update κ kb y.val) ℓ *
      wordBlock Kt.q (Kt.pass true) W y.val (κ kb) (((visitNames hs).headD ([], [])).1.map ℓ)
        (((visitNames hs).getLastD ([], [])).2.map ℓ)
  tree : ∀ κ ℓ ℓ' : ℕ → ℕ, (∀ k ∈ fr.corners, κ k < Kt.q) → (∀ m, m ∉ visitLegs (visitNames hs) → ℓ' m = ℓ m) →
    fr'.vertexProd Kt κ ℓ' = sumVars (fun _ => Kt.q) (HLeaf.cornerNames (hs.map Prod.fst))
      (fun κ₁ => Ψ κ₁ ℓ * cornerBlocks Kt W hs κ κ₁ ℓ') κ
  host : ∀ κ ℓ : ℕ → ℕ, fr.hostProd Kt κ ℓ =
    Matrix.trace ((hs.map fun h => h.1.mat Kt κ ℓ).prod * cornerAt Kt true (κ kb)) * Rh κ ℓ
  host' : ∀ κ ℓ ℓ' : ℕ → ℕ, (∀ m, m ∉ visitLegs (visitNames hs) → ℓ' m = ℓ m) →
    fr'.hostProd Kt κ ℓ' =
      Matrix.trace ((hs.map fun h => (HLeaf.visited W h).mat Kt κ ℓ').prod * cornerAt Kt true (κ kb)) * Rh κ ℓ
  Rh_off : ∀ κ κ' ℓ : ℕ → ℕ, (∀ m, m ∉ HLeaf.cornerNames (hs.map Prod.fst) ++ [kb] → κ m = κ' m) →
    Rh κ ℓ = Rh κ' ℓ
  outer_off : ∀ κ κ' ℓ : ℕ → ℕ, (∀ m, m ∉ HLeaf.cornerNames (hs.map Prod.fst) ++ [kb] → κ m = κ' m) →
    fr.outerVal Kt κ ℓ = fr.outerVal Kt κ' ℓ
  region : ∀ κ ℓ ℓ' : ℕ → ℕ, (∀ m, m ∉ visitLegs (visitNames hs) → ℓ' m = ℓ m) →
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' = fr.regionProd ℓ * fr.outerVal Kt κ ℓ * visitCups (visitNames hs) ℓ'

/-- The name of every listed corner leaf is a corner name. -/
theorem mem_cornerNames {k : ℕ} {sh : Bool} : ∀ {L : List HLeaf}, HLeaf.corner k sh ∈ L → k ∈ HLeaf.cornerNames L
  | [], h => absurd h List.not_mem_nil
  | h' :: L, h => by
      rcases List.mem_cons.mp h with e | e
      · subst e; simp [HLeaf.cornerNames]
      · cases h' <;> simp [HLeaf.cornerNames, mem_cornerNames e]

namespace HostVisitStep

variable {W : Word} {fr fr' : Frame D} (st : HostVisitStep Kt W fr fr')

include st in
/-- **The value is kept by a host visit** (Section 14). -/
theorem value_eq (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
    (ML : MagicBlocks Kt.dim letters Kt.q (Kt.pass false)) (MR : MagicBlocks Kt.dim letters Kt.q (Kt.pass true))
    (old : MagicBlocks.OnWord letters W)
    (cube : WordCube Kt.dim Kt.q (Kt.pass false) (Kt.pass true) W (crossingEntry Kt.H) (crossingEntry Kt.H))
    (m₁ m₂ : ℕ) : fr.value Kt m₁ m₂ = fr'.value Kt m₁ m₂ := by
  set cs := HLeaf.cornerNames (st.hs.map Prod.fst) with hcs
  set N := visitLegs (visitNames st.hs) with hN
  have hnd : (cs ++ [st.kb] ++ st.rest).Nodup := st.cornersPerm.nodup_iff.mp st.cornersNodup
  have ndcs : cs.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
  have hkb : st.kb ∉ cs := fun h =>
    (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 st.kb h st.kb List.mem_cons_self rfl
  have hfl : ∀ h ∈ st.hs, ∀ s f, h.1 = .fringe s f → f.leaves = [] := fun h hh s f e =>
    (st.fringes_ok h hh s f e).1
  have hrest : ∀ k ∈ st.rest, k ∉ cs ++ [st.kb] := fun k hk hk' => (List.nodup_append.mp hnd).2.2 k hk' k hk rfl
  unfold Frame.value
  rw [st.legs', st.corners']
  refine sumVars_surgery_names Kt.q (fr.ldim Kt) (fr'.ldim Kt) fr.corners fr.legs N (cs ++ [st.kb]) st.rest
    st.cornersPerm st.cornersNodup (fun n hn' => by simp only [Frame.ldim, st.ltr_old n hn'])
    (fr.integrand Kt) (fr'.integrand Kt) (markBase m₁ m₂) (fun _ => 0) ?_
  intro κ ℓ hκ hℓ
  -- the colours of the corners stay below `Kt.q` when those of `kb` and of the names `cs` are set
  have range : ∀ (κ' : ℕ → ℕ) (w : Fin Kt.q), Visits (fun _ => Kt.q) cs κ κ' →
      ∀ k ∈ fr.corners, Function.update κ' st.kb w.val k < Kt.q := by
    intro κ' w hκ' k hk
    rcases List.mem_append.mp (st.cornersPerm.subset hk) with hk | hk
    · rcases List.mem_append.mp hk with hk | hk
      · rw [Function.update_of_ne (fun e' : k = st.kb => hkb (e' ▸ hk))]
        exact hκ'.1 k hk
      · rw [List.mem_singleton.mp hk, Function.update_self]
        exact w.isLt
    · have h' := hrest k hk
      rw [Function.update_of_ne (fun e' => h' (by simp [e'])), hκ'.2 k (fun hc => h' (List.mem_append_left _ hc))]
      exact hκ.1 k hk
  set R := st.Rh κ ℓ * fr.regionProd ℓ * fr.outerVal Kt κ ℓ with hR
  set t := ((visitNames st.hs).headD ([], [])).1.map ℓ with ht
  set u := ((visitNames st.hs).getLastD ([], [])).2.map ℓ with hu
  have hrange : ∀ h ∈ st.hs, ∀ m, (m ∈ h.2.1 ∨ m ∈ h.2.2) → m ∉ N → ℓ m < Kt.dim (fr'.ltr m).1 := by
    intro h hh m hm hg
    have hm' := st.sides_old h hh m hm hg
    rw [st.ltr_old m hm']
    exact hℓ.1 m hm'
  -- the validity of the two sides of the stack
  have hne' : visitNames st.hs ≠ [] := by simpa [visitNames] using st.ne
  have vu : Valid Kt.dim W u := by
    have hm : (visitNames st.hs).getLastD ([], []) ∈ visitNames st.hs := getLastD_mem_of_ne_nil _ hne'
    obtain ⟨h, hh, he⟩ := List.mem_map.mp hm
    rw [hu, ← he]
    refine valid_of_dims Kt.dim fr'.ltr ℓ _ W (st.dims h hh).2 fun m hm => hrange h hh m (.inr hm) fun hg => ?_
    have := (st.ends m hg).2
    rw [← he] at this
    exact this hm
  have vt : Valid Kt.dim W t := by
    obtain ⟨h, hs', e⟩ : ∃ h hs', st.hs = h :: hs' := List.exists_cons_of_ne_nil st.ne
    have hh : h ∈ st.hs := by rw [e]; exact List.mem_cons_self
    have hends := st.ends
    have hrange' := hrange h hh
    rw [ht]
    simp only [visitNames, e, List.map_cons, List.headD_cons, List.map_reverse] at hends ⊢
    refine valid_reverse_of_dims Kt.dim fr'.ltr ℓ _ W (st.dims h hh).1
      fun m hm => hrange' m (.inl hm) fun hg => ?_
    rw [hN, visitNames, e] at hg
    exact (hends m hg).1 (List.mem_reverse.mpr hm)
  -- the canonical form of both sides: old colours, colour of the stack, new legs, new colours
  set X := sumVars (fun _ => Kt.q) cs (fun κ₂ => ∑ y : Fin Kt.q, sumVars (fr'.ldim Kt) N (fun ℓ' =>
    sumVars (fun _ => Kt.q) cs (fun κ₃ => st.Ψ (Function.update κ₂ st.kb y.val) ℓ *
      cornerBlocks Kt W st.hs κ₃ κ₂ ℓ' *
      Matrix.trace (Qc Kt.H y * (st.hs.map fun h => (HLeaf.visited W h).mat Kt κ₃ ℓ').prod) *
        visitCups (visitNames st.hs) ℓ' * R) κ₂) ℓ) κ with hX
  -- the old side
  have lhs : sumVars (fun _ => Kt.q) (cs ++ [st.kb]) (fun κ₁ => fr.integrand Kt κ₁ ℓ) κ = X := by
    rw [sumVars_append]
    refine sumVars_congr_on _ cs _ _ κ fun κ₂ hκ₂ => ?_
    simp only [sumVars]
    -- at the colour `w` of the corner of the stack
    have e : ∀ w : Fin Kt.q, fr.integrand Kt (Function.update κ₂ st.kb w.val) ℓ =
        (∑ y : Fin Kt.q, st.Ψ (Function.update κ₂ st.kb y.val) ℓ * wordBlock Kt.q (Kt.pass true) W y.val w.val t u) *
          Matrix.trace (Qc Kt.H w * (st.hs.map fun h => h.1.mat Kt κ₂ ℓ).prod) * R := by
      intro w
      have off : ∀ m, m ∉ cs ++ [st.kb] → Function.update κ₂ st.kb w.val m = κ m := fun m hm => by
        rw [Function.update_of_ne (fun e' => hm (by simp [e'])), hκ₂.2 m (fun hm' => hm (by simp [hm']))]
      simp only [Frame.integrand]
      rw [st.bent _ ℓ (range κ₂ w hκ₂), st.host, st.Rh_off _ κ ℓ off, st.outer_off _ κ ℓ off, Function.update_self]
      simp only [Function.update_idem]
      rw [leaves_prod_congr ℓ st.hs hfl (κa := Function.update κ₂ st.kb w.val) (κb := κ₂) fun k hk =>
        Function.update_of_ne (fun e' : k = st.kb => hkb (e' ▸ hk)) _ _, cornerAt_of_lt true w.isLt,
        Matrix.trace_mul_comm]
      simp only [hR, corner, ↓reduceIte, Fin.eta, ← ht, ← hu]
      ring
    rw [Finset.sum_congr rfl fun w _ => e w]
    -- the trace duality at the corner of the stack
    have e₂ : (∑ w : Fin Kt.q, (∑ y : Fin Kt.q, st.Ψ (Function.update κ₂ st.kb y.val) ℓ *
          wordBlock Kt.q (Kt.pass true) W y.val w.val t u) *
          Matrix.trace (Qc Kt.H w * (st.hs.map fun h => h.1.mat Kt κ₂ ℓ).prod) * R) =
        ∑ y : Fin Kt.q, st.Ψ (Function.update κ₂ st.kb y.val) ℓ *
          Matrix.trace (Qc Kt.H y * hostPassage Kt.dim Kt.H (Kt.pass false) (Kt.pass true) W t u
            ((st.hs.map fun h => h.1.mat Kt κ₂ ℓ).prod)) * R := by
      simp only [trace_Qc_hostPassage hH hn ML MR W old cube t u vt vu, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by ring
    rw [e₂]
    refine Finset.sum_congr rfl fun y _ => ?_
    -- the host passage read on the visits
    have hc : ∀ h ∈ st.hs, ∀ k s, h.1 = .corner k s → κ₂ k < Kt.q := fun h hh k s e' =>
      hκ₂.1 k (mem_cornerNames (sh := s) (List.mem_map.mpr ⟨h, hh, e'⟩))
    have core := trace_hostPassage_visits hH hn ML MR fr'.ltr W old cube (Qc Kt.H y) st.hs κ₂ ℓ st.ne
      st.legsNodup st.ends st.dims hrange ndcs hc st.fringes_ok
    rw [← ht, ← hu] at core
    rw [core]
    rw [← sumVars_mul_left, ← sumVars_mul_right]
    refine sumVars_congr _ _ _ _ _ fun ℓ' => ?_
    rw [← sumVars_mul_right, ← sumVars_mul_left, ← sumVars_mul_right]
    refine sumVars_congr _ _ _ _ _ fun κ₃ => ?_
    ring
  -- the new side
  have rhs : sumVars (fun _ => Kt.q) (cs ++ [st.kb])
      (fun κ₁ => sumVars (fr'.ldim Kt) N (fr'.integrand Kt κ₁) ℓ) κ = X := by
    rw [sumVars_append]
    -- the integrand at the new colours `κ₃` (on `cs`) and `w` (at `kb`)
    have e : ∀ κ₃ : ℕ → ℕ, Visits (fun _ => Kt.q) cs κ κ₃ → ∀ w : Fin Kt.q,
        sumVars (fr'.ldim Kt) N (fr'.integrand Kt (Function.update κ₃ st.kb w.val)) ℓ =
          sumVars (fun _ => Kt.q) cs (fun κ₂ => sumVars (fr'.ldim Kt) N (fun ℓ' =>
            st.Ψ κ₂ ℓ * cornerBlocks Kt W st.hs κ₃ κ₂ ℓ' *
              Matrix.trace (Qc Kt.H w * (st.hs.map fun h => (HLeaf.visited W h).mat Kt κ₃ ℓ').prod) *
                visitCups (visitNames st.hs) ℓ' * R) ℓ) (Function.update κ st.kb w.val) := by
      intro κ₃ hκ₃ w
      have off : ∀ m, m ∉ cs ++ [st.kb] → Function.update κ₃ st.kb w.val m = κ m := fun m hm => by
        rw [Function.update_of_ne (fun e' => hm (by simp [e'])), hκ₃.2 m (fun hm' => hm (by simp [hm']))]
      rw [← sumVars_sumVars_comm]
      refine sumVars_congr_on _ N _ _ ℓ fun ℓ' hℓ' => ?_
      simp only [Frame.integrand]
      rw [st.tree _ ℓ ℓ' (range κ₃ w hκ₃) hℓ'.2, st.host' _ ℓ ℓ' hℓ'.2, mul_assoc _ (fr'.regionProd ℓ'),
        st.region _ ℓ ℓ' hℓ'.2,
        st.Rh_off _ κ ℓ off, st.outer_off _ κ ℓ off, Function.update_self]
      rw [sumVars_base_off _ _ cs (Function.update κ₃ st.kb w.val) (Function.update κ st.kb w.val) fun m hm => by
        by_cases e' : m = st.kb
        · subst e'; simp
        · rw [Function.update_of_ne e', Function.update_of_ne e', hκ₃.2 m hm]]
      rw [visited_prod_congr W ℓ' st.hs hfl (κa := Function.update κ₃ st.kb w.val) (κb := κ₃) fun k hk =>
        Function.update_of_ne (fun e' : k = st.kb => hkb (e' ▸ hk)) _ _, cornerAt_of_lt true w.isLt,
        Matrix.trace_mul_comm, ← sumVars_mul_right, ← sumVars_mul_right]
      refine sumVars_congr _ cs _ _ _ fun κ₂ => ?_
      rw [cornerBlocks_congr W κ₂ ℓ' st.hs (κa := Function.update κ₃ st.kb w.val) (κb := κ₃) fun k hk =>
        Function.update_of_ne (fun e' : k = st.kb => hkb (e' ▸ hk)) _ _]
      simp only [hR, corner, ↓reduceIte, Fin.eta]
      ring
    rw [sumVars_congr_on _ cs _ _ κ fun κ₃ hκ₃ => by
      simp only [sumVars]
      exact Finset.sum_congr rfl fun w _ => e κ₃ hκ₃ w]
    rw [sumVars_fin_sum]
    rw [hX, sumVars_fin_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sumVars_sumVars_comm, sumVars_update_comm _ st.kb w.val cs hkb]
    refine sumVars_congr_on _ cs _ _ κ fun κ₂ hκ₂ => ?_
    rw [← sumVars_sumVars_comm]
    refine sumVars_congr _ N _ _ _ fun ℓ' => ?_
    rw [sumVars_base_off _ _ cs κ κ₂ fun m hm => (hκ₂.2 m hm).symm]
    refine sumVars_congr _ cs _ _ _ fun κ₃ => ?_
    rw [cornerBlocks_congr_old W κ₃ ℓ' st.hs (κa := Function.update κ₂ st.kb w.val) (κb := κ₂) fun k hk =>
      Function.update_of_ne (fun e' : k = st.kb => hkb (e' ▸ hk)) _ _]
  rw [lhs, rhs]

end HostVisitStep

end SymPlGH.Decision.Even.Open
