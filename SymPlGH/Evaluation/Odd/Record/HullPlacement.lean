module

public import SymPlGH.Evaluation.Odd.Record.HullBlockMarginal
public import SymPlGH.Evaluation.Odd.Record.BlockFibreDensity

/-!
# A rank-one projection placed on an interval and fixing a state

See Section 15.

The site vector of a function of the row and column index lists (`siteVec`) turns the Kronecker product of two states
into the product of the functions on the two parts of the index lists (`siteKron_siteVec`), and its operator carries
the Koszul sign of the coordinates (`opOf_siteVec`). The unit of a word of pieces (`VDiag.unitWord`) reads as the
identity on index lists (`omega_unitWord`); a state of a middle word is placed between two words of units by
`VDiag.placeMid`. The density of a homogeneous vector `φ` of the middle word placed between the identities of the
outer words (`placedVec`) has as operator the plain projection onto `φ` on the middle positions, the Koszul signs
cancelling on its support (`opOf_placed`, by `siteSignL_mid`). If this operator times `F F^*` is `F F^*` and `F` is
not zero, the plain projection onto `φ` on the middle positions fixes `F` (`hullFix_of_placed`); such placed
projections at the hulls of all groups of a built family give the block form of `F` (`blockForm_of_placed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace HullProduct

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn SiteMatrix WordSiteIdx siteKron siteAppendEquiv siteUnit)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : VGens R}

/-! ## Site vectors of concatenated words -/

/-- The row numbers of a joined site index are those of the two parts, concatenated. -/
theorem nats_rowOf_append_symm : ∀ (U₁ U₂ : List (Fin G.pieces)) (y₁ : WordSiteIdx (pieceSites G.spin G.parity) U₁)
    (y₂ : WordSiteIdx (pieceSites G.spin G.parity) U₂),
    wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity)
        ((siteAppendEquiv (pieceSites G.spin G.parity) U₁ U₂).symm (y₁, y₂))) =
      wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y₁) ++
        wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y₂)
  | [], _, _, _ => rfl
  | _ :: U₁, U₂, y₁, y₂ => by
    have ih := nats_rowOf_append_symm U₁ U₂ y₁.2 y₂
    change y₁.1.1.val :: wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity)
      ((siteAppendEquiv (pieceSites G.spin G.parity) U₁ U₂).symm (y₁.2, y₂))) = _
    rw [ih]
    rfl

/-- The column numbers of a joined site index are those of the two parts, concatenated. -/
theorem nats_colOf_append_symm : ∀ (U₁ U₂ : List (Fin G.pieces)) (y₁ : WordSiteIdx (pieceSites G.spin G.parity) U₁)
    (y₂ : WordSiteIdx (pieceSites G.spin G.parity) U₂),
    wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity)
        ((siteAppendEquiv (pieceSites G.spin G.parity) U₁ U₂).symm (y₁, y₂))) =
      wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y₁) ++
        wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y₂)
  | [], _, _, _ => rfl
  | _ :: U₁, U₂, y₁, y₂ => by
    have ih := nats_colOf_append_symm U₁ U₂ y₁.2 y₂
    change y₁.1.2.val :: wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity)
      ((siteAppendEquiv (pieceSites G.spin G.parity) U₁ U₂).symm (y₁.2, y₂))) = _
    rw [ih]
    rfl

/-- **The Kronecker product of two site vectors** is the site vector of the product of their functions on the two
parts of the index lists. -/
theorem siteKron_siteVec (U₁ U₂ : List (Fin G.pieces)) (f g : List ℕ → List ℕ → ℂ) :
    siteKron (siteVec U₁ f) (siteVec U₂ g) = siteVec (U₁ ++ U₂) fun r c =>
      f (r.take U₁.length) (c.take U₁.length) * g (r.drop U₁.length) (c.drop U₁.length) := by
  ext y u
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (siteAppendEquiv (pieceSites G.spin G.parity) U₁ U₂).symm.surjective y
  simp only [siteKron, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, siteVec,
    Matrix.of_apply]
  rw [nats_rowOf_append_symm, nats_colOf_append_symm]
  have h1 := length_nats G.spin (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y₁)
  have h2 := length_nats G.spin (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y₁)
  rw [List.take_left' h1, List.take_left' h2, List.drop_left' h1, List.drop_left' h2]

/-- **The operator of a site vector** at two basis tuples: the Koszul sign of their coordinate times the function. -/
theorem opOf_siteVec (U : List (Fin G.pieces)) (f : List ℕ → List ℕ → ℂ) (s s' : WordIdx G.spin U) :
    opOf (parity := G.parity) U (siteVec U f) s s' =
      sgn ℂ (siteSignL (wordProfile G.parity U) (List.range U.length) (wordIdxNats s) (wordIdxNats s')) *
        f (wordIdxNats s) (wordIdxNats s') := by
  unfold opOf siteVec
  rw [Matrix.of_apply, rowOf_siteIdx, colOf_siteIdx, signExp_siteIdx]

/-! ## The units of a word -/

/-- **The unit of a word of pieces**: the tensor product of the units of its letters. -/
def VDiag.unitWord : ∀ W : List (Fin G.pieces), VDiag G [] W
  | [] => VDiag.id []
  | a :: W => VDiag.tensor (U := []) (V := [a]) (U' := []) (V' := W) (VDiag.unit a) (VDiag.unitWord W)

/-- The site unit of a piece is the site vector of the diagonal. -/
theorem siteUnit_eq_siteVec (a : Fin G.pieces) :
    siteUnit (S := pieceSites G.spin G.parity) (𝕜 := ℂ) a =
      siteVec (G := G) [a] fun r c => if r = c then 1 else 0 := by
  ext y u
  simp only [siteUnit, siteVec, Matrix.of_apply]
  change _ = if [y.1.1.val] = [y.1.2.val] then (1 : ℂ) else 0
  by_cases h : y.1.1 = y.1.2
  · simp [h]
  · have h' : ¬ [y.1.1.val] = [y.1.2.val] := fun e => h (Fin.ext (List.cons.inj e).1)
    simp [h, h']

/-- **The unit of a word reads as the identity on index lists.** -/
theorem omega_unitWord : ∀ W : List (Fin G.pieces),
    (VDiag.unitWord (G := G) W).omega = siteVec W fun r c => if r = c then 1 else 0
  | [] => by
    ext y u
    simp [VDiag.unitWord, VDiag.omega, siteVec]
  | a :: W => by
    change siteKron (siteUnit (S := pieceSites G.spin G.parity) a) (VDiag.unitWord (G := G) W).omega = _
    rw [omega_unitWord W, siteUnit_eq_siteVec, siteKron_siteVec]
    ext y u
    simp only [siteVec, Matrix.of_apply, List.length_singleton]
    generalize wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y) = r
    generalize wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y) = c
    by_cases h : r = c
    · subst h
      simp
    · have h12 : ¬ (r.take 1 = c.take 1 ∧ r.drop 1 = c.drop 1) := fun hh =>
        h (by rw [← List.take_append_drop 1 r, hh.1, hh.2, List.take_append_drop])
      by_cases h1 : r.take 1 = c.take 1
      · have h2 : ¬ r.drop 1 = c.drop 1 := fun h2 => h12 ⟨h1, h2⟩
        simp only [h1, h2, h, ↓reduceIte, mul_zero]
      · simp only [h1, h, ↓reduceIte, zero_mul]

/-- **A state of a middle word placed between two words of units.** -/
def VDiag.placeMid (W₁ M W₂ : List (Fin G.pieces)) (p : VDiag G [] M) : VDiag G [] (W₁ ++ M ++ W₂) :=
  VDiag.tensor (U := []) (V := W₁ ++ M) (U' := []) (V' := W₂)
    (VDiag.tensor (U := []) (V := W₁) (U' := []) (V' := M) (VDiag.unitWord W₁) p) (VDiag.unitWord W₂)

/-! ## Koszul exponents agreeing outside a middle interval -/

/-- The site sign depends only on the entries of the rows and columns at the positions. -/
theorem siteSignL_congr (P : ℕ → ℕ → ZMod 2) {r c r' c' : List ℕ} (pos : List ℕ)
    (h : ∀ q ∈ pos, r.getD q 0 = r'.getD q 0 ∧ c.getD q 0 = c'.getD q 0) :
    siteSignL P pos r c = siteSignL P pos r' c' := by
  have e := siteSignL_map P P id r c r' c' pos fun q hq => by
    simp only [id_eq]
    rw [(h q hq).1, (h q hq).2]
    exact ⟨rfl, rfl⟩
  rwa [List.map_id] at e

/-- The site sign is `0` when the rows and columns agree at the positions. -/
theorem siteSignL_eq_zero_of_agree (P : ℕ → ℕ → ZMod 2) {r c : List ℕ} (pos : List ℕ)
    (h : ∀ q ∈ pos, r.getD q 0 = c.getD q 0) : siteSignL P pos r c = 0 := by
  rw [siteSignL_congr P (r' := c) (c' := c) pos fun q hq => ⟨h q hq, rfl⟩]
  exact siteSignL_diag P pos c

/-- The row and column parity is `0` when the rows and columns agree at the positions. -/
theorem rcPar_eq_zero_of_agree (P : ℕ → ℕ → ZMod 2) {r c : List ℕ} (pos : List ℕ)
    (h : ∀ q ∈ pos, r.getD q 0 = c.getD q 0) : rcPar P pos r c = 0 := by
  unfold rcPar
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  rw [h q hq]
  generalize P q (c.getD q 0) = y
  revert y
  decide

/-- **The Koszul exponent of coordinates agreeing outside a middle interval** is that of the middle interval, when
the parities of the rows and of the columns agree there. -/
theorem siteSignL_mid (P : ℕ → ℕ → ZMod 2) (l m n : ℕ) {r c : List ℕ}
    (hl : ∀ q < l, r.getD q 0 = c.getD q 0) (hr : ∀ q, l + m ≤ q → r.getD q 0 = c.getD q 0)
    (hpar : rcPar P (List.range' l m) r c = 0) :
    siteSignL P (List.range (l + m + n)) r c = siteSignL P (List.range' l m) r c := by
  have e1 : List.range' 0 l ++ List.range' l m = List.range' 0 (l + m) := by
    have e := List.range'_append_1 (s := 0) (m := l) (n := m)
    rwa [Nat.zero_add] at e
  have e2 : List.range' 0 (l + m) ++ List.range' (l + m) n = List.range' 0 (l + m + n) := by
    have e := List.range'_append_1 (s := 0) (m := l + m) (n := n)
    rwa [Nat.zero_add] at e
  rw [List.range_eq_range', ← e2, ← e1, siteSignL_append, siteSignL_append]
  have h1 : siteSignL P (List.range' 0 l) r c = 0 :=
    siteSignL_eq_zero_of_agree P _ fun q hq => hl q (by rw [List.mem_range'_1] at hq; omega)
  have h3 : siteSignL P (List.range' (l + m) n) r c = 0 :=
    siteSignL_eq_zero_of_agree P _ fun q hq => hr q (by rw [List.mem_range'_1] at hq; omega)
  have h4 : rcPar P (List.range' (l + m) n) r c = 0 :=
    rcPar_eq_zero_of_agree P _ fun q hq => hr q (by rw [List.mem_range'_1] at hq; omega)
  rw [h1, h3, h4, hpar]
  ring

/-- The entries of the window of `L` from `l` are the entries of `L` shifted by `l`. -/
theorem getD_winL {L : List ℕ} {l m i : ℕ} (hi : i < m) : (winL L l m).getD i 0 = L.getD (l + i) 0 := by
  simp only [winL, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi, ↓reduceIte]

/-- The Koszul exponent on a window of positions is that of the window word at the window index lists. -/
theorem siteSignL_range'_wword (U : List (Fin G.pieces)) (l m : ℕ) (r c : List ℕ) :
    siteSignL (wordProfile G.parity U) (List.range' l m) r c =
      siteSignL (wordProfile G.parity (wword U l m)) (List.range m) (winL r l m) (winL c l m) := by
  rw [List.range'_eq_map_range]
  refine siteSignL_map _ _ _ r c _ _ (List.range m) fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [getD_winL hi', getD_winL hi', wordProfile_wword G.parity U l m i hi', wordProfile_wword G.parity U l m i hi']
  exact ⟨rfl, rfl⟩

/-- The parities of the rows and of the columns on a window of positions. -/
theorem rcPar_range' (U : List (Fin G.pieces)) {l m : ℕ} (hlm : l + m ≤ U.length) {r c : List ℕ}
    (hr : r.length = U.length) (hc : c.length = U.length) :
    rcPar (wordProfile G.parity U) (List.range' l m) r c =
      parL G.parity (wword U l m) (winL r l m) + parL G.parity (wword U l m) (winL c l m) := by
  have key : ∀ L : List ℕ, L.length = U.length →
      ((List.range' l m).map fun q => wordProfile G.parity U q (L.getD q 0)).sum =
        parL G.parity (wword U l m) (winL L l m) := by
    intro L hL
    rw [← sum_profile_window G.parity hlm hL, List.range'_eq_map_range, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    simp only [Function.comp_apply]
    rw [getD_winL (List.mem_range.mp hi)]
  unfold rcPar
  rw [List.sum_map_add, key r hr, key c hc]

/-- The window of `W₁ ++ M ++ W₂` after `W₁` of the length of `M` is `M`. -/
theorem wword_append_mid (W₁ M W₂ : List (Fin G.pieces)) : wword (W₁ ++ M ++ W₂) W₁.length M.length = M := by
  unfold wword
  rw [List.append_assoc, List.drop_left, List.take_left]

/-! ## Sums over the basis tuples agreeing outside a middle word -/

/-- **A sum over the basis tuples agreeing with `s` outside the middle word** is a sum over the basis tuples of the
middle word. -/
theorem sum_mid (W₁ M W₂ : List (Fin G.pieces)) (s : WordIdx G.spin (W₁ ++ M ++ W₂)) (g : List ℕ → ℂ) :
    ∑ s' : WordIdx G.spin (W₁ ++ M ++ W₂),
        (if (wordIdxNats s).take W₁.length = (wordIdxNats s').take W₁.length ∧
            (wordIdxNats s).drop (W₁.length + M.length) = (wordIdxNats s').drop (W₁.length + M.length) then
          g (winL (wordIdxNats s') W₁.length M.length) else 0) =
      ∑ w : WordIdx G.spin M, g (wordIdxNats w) := by
  have hv := valid_nats G.spin s
  have hw₁ : (W₁ ++ M ++ W₂).take W₁.length = W₁ := by rw [List.append_assoc, List.take_left]
  have hw₂ : (W₁ ++ M ++ W₂).drop (W₁.length + M.length) = W₂ := by rw [← List.length_append, List.drop_left]
  obtain ⟨s₁, hs₁⟩ := (exists_wordIdx_iff G.spin W₁ ((wordIdxNats s).take W₁.length)).2
    (by have h := hv.take G.spin W₁.length; rwa [hw₁] at h)
  obtain ⟨s₃, hs₃⟩ := (exists_wordIdx_iff G.spin W₂ ((wordIdxNats s).drop (W₁.length + M.length))).2
    (by have h := hv.drop G.spin (W₁.length + M.length); rwa [hw₂] at h)
  have e₁ := sum_append_nats G.spin (fun L =>
    if (wordIdxNats s).take W₁.length = L.take W₁.length ∧
        (wordIdxNats s).drop (W₁.length + M.length) = L.drop (W₁.length + M.length) then
      g (winL L W₁.length M.length) else 0) (W₁ ++ M) W₂
  have e₂ := sum_append_nats G.spin (fun L => ∑ b : WordIdx G.spin W₂,
    (if (wordIdxNats s).take W₁.length = (L ++ wordIdxNats b).take W₁.length ∧
        (wordIdxNats s).drop (W₁.length + M.length) = (L ++ wordIdxNats b).drop (W₁.length + M.length) then
      g (winL (L ++ wordIdxNats b) W₁.length M.length) else 0)) W₁ M
  rw [e₁, e₂]
  have hsplit : ∀ (a₁ : WordIdx G.spin W₁) (a₂ : WordIdx G.spin M) (b : WordIdx G.spin W₂),
      (if (wordIdxNats s).take W₁.length = (wordIdxNats a₁ ++ wordIdxNats a₂ ++ wordIdxNats b).take W₁.length ∧
          (wordIdxNats s).drop (W₁.length + M.length) =
            (wordIdxNats a₁ ++ wordIdxNats a₂ ++ wordIdxNats b).drop (W₁.length + M.length) then
        g (winL (wordIdxNats a₁ ++ wordIdxNats a₂ ++ wordIdxNats b) W₁.length M.length) else 0) =
        if s₁ = a₁ ∧ s₃ = b then g (wordIdxNats a₂) else 0 := by
    intro a₁ a₂ b
    have h1 := length_nats G.spin a₁
    have h2 := length_nats G.spin a₂
    have et : (wordIdxNats a₁ ++ wordIdxNats a₂ ++ wordIdxNats b).take W₁.length = wordIdxNats a₁ := by
      rw [List.append_assoc, List.take_left' h1]
    have ed : (wordIdxNats a₁ ++ wordIdxNats a₂ ++ wordIdxNats b).drop (W₁.length + M.length) =
        wordIdxNats b := by
      rw [← h1, ← h2, ← List.length_append, List.drop_left]
    have ew : winL (wordIdxNats a₁ ++ wordIdxNats a₂ ++ wordIdxNats b) W₁.length M.length = wordIdxNats a₂ := by
      unfold winL
      rw [List.append_assoc, List.drop_left' h1, List.take_left' h2]
    have hiff : ((wordIdxNats s).take W₁.length = wordIdxNats a₁ ∧
        (wordIdxNats s).drop (W₁.length + M.length) = wordIdxNats b) ↔ (s₁ = a₁ ∧ s₃ = b) := by
      rw [← hs₁, ← hs₃]
      exact ⟨fun h => ⟨wordIdxNats_injective h.1, wordIdxNats_injective h.2⟩,
        fun h => by rw [h.1, h.2]; exact ⟨rfl, rfl⟩⟩
    rw [et, ed, ew]
    exact if_congr hiff rfl rfl
  simp_rw [hsplit]
  rw [Finset.sum_eq_single s₁ (fun a₁ _ ha₁ => Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b _ => by
    simp [Ne.symm ha₁]) (by simp)]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.sum_eq_single s₃ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-! ## The operator of a placed density -/

/-- **The operator of a placed density of a homogeneous vector** is the plain projection onto the vector on the
middle positions: the identity outside, the Koszul signs cancelling on its support. -/
theorem opOf_placed (W₁ M W₂ : List (Fin G.pieces)) (φ : List ℕ → ℂ)
    (hφ : Spinor.Homogeneous G.parity (fun w : WordIdx G.spin M => φ (wordIdxNats w)))
    (s s' : WordIdx G.spin (W₁ ++ M ++ W₂)) :
    opOf (parity := G.parity) (W₁ ++ M ++ W₂)
        (siteKron (siteKron (siteVec W₁ fun r c => if r = c then 1 else 0)
          (spinorDensity (parity := G.parity) M fun w => φ (wordIdxNats w)))
          (siteVec W₂ fun r c => if r = c then 1 else 0)) s s' =
      if (wordIdxNats s).take W₁.length = (wordIdxNats s').take W₁.length ∧
          (wordIdxNats s).drop (W₁.length + M.length) = (wordIdxNats s').drop (W₁.length + M.length) then
        φ (winL (wordIdxNats s) W₁.length M.length) * star (φ (winL (wordIdxNats s') W₁.length M.length))
      else 0 := by
  rw [spinorDensity_eq_siteVec G M φ, siteKron_siteVec, siteKron_siteVec, opOf_siteVec]
  simp only [List.length_append]
  have hvr := valid_nats G.spin s
  have hvc := valid_nats G.spin s'
  generalize wordIdxNats s = r at hvr ⊢
  generalize wordIdxNats s' = c at hvc ⊢
  have hrU := hvr.length G.spin
  have hcU := hvc.length G.spin
  rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take, List.drop_take,
    Nat.add_sub_cancel_left]
  change sgn ℂ _ * ((_ * (sgn ℂ (siteSignL (wordProfile G.parity M) (List.range M.length) (winL r W₁.length M.length)
    (winL c W₁.length M.length)) * (φ (winL r W₁.length M.length) * star (φ (winL c W₁.length M.length))))) * _) = _
  by_cases h1 : r.take W₁.length = c.take W₁.length
  swap
  · simp [h1]
  by_cases h2 : r.drop (W₁.length + M.length) = c.drop (W₁.length + M.length)
  swap
  · simp [h2]
  simp only [h1, h2, and_self, ↓reduceIte, one_mul, mul_one]
  by_cases hz : φ (winL r W₁.length M.length) * star (φ (winL c W₁.length M.length)) = 0
  · rw [hz, mul_zero, mul_zero]
  have hzr : φ (winL r W₁.length M.length) ≠ 0 := fun h => hz (by rw [h, zero_mul])
  have hzc : φ (winL c W₁.length M.length) ≠ 0 := fun h => hz (by rw [h, star_zero, mul_zero])
  have hlm : W₁.length + M.length ≤ (W₁ ++ M ++ W₂).length := by simp
  -- the parities of the two middle index lists agree
  have hparL : ∀ L : List ℕ, Valid G.spin (W₁ ++ M ++ W₂) L → φ (winL L W₁.length M.length) ≠ 0 →
      parL G.parity M (winL L W₁.length M.length) = hφ.choose := by
    intro L hL hφL
    have hw := hL.winL G.spin W₁.length M.length
    rw [wword_append_mid] at hw
    obtain ⟨w, hw'⟩ := (exists_wordIdx_iff G.spin M _).2 hw
    rw [← hw', ← spinParity_eq_parL]
    exact hφ.choose_spec w (by show φ (wordIdxNats w) ≠ 0; rw [hw']; exact hφL)
  have hpar : rcPar (wordProfile G.parity (W₁ ++ M ++ W₂)) (List.range' W₁.length M.length) r c = 0 := by
    rw [rcPar_range' (W₁ ++ M ++ W₂) hlm hrU hcU, wword_append_mid, hparL r hvr hzr, hparL c hvc hzc]
    generalize hφ.choose = x
    revert x
    decide
  have hl : ∀ q < W₁.length, r.getD q 0 = c.getD q 0 := by
    intro q hq
    have e := congrArg (fun L => L.getD q 0) h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hq] using e
  have hr : ∀ q, W₁.length + M.length ≤ q → r.getD q 0 = c.getD q 0 := by
    intro q hq
    have e := congrArg (fun L => L.getD (q - (W₁.length + M.length)) 0) h2
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' hq] using e
  rw [siteSignL_mid _ W₁.length M.length W₂.length hl hr hpar, siteSignL_range'_wword, wword_append_mid,
    ← mul_assoc, sgn_mul_self_one, one_mul]

/-! ## A placed projection fixing the density of a spinor -/

/-- The site vector of a homogeneous vector placed on the middle word between two words of units. -/
def placedVec (W₁ M W₂ : List (Fin G.pieces)) (φ : List ℕ → ℂ) :
    SiteMatrix ℂ (pieceSites G.spin G.parity) [] (W₁ ++ M ++ W₂) :=
  siteKron (siteKron (siteVec W₁ fun r c => if r = c then 1 else 0)
    (spinorDensity (parity := G.parity) M fun w => φ (wordIdxNats w)))
    (siteVec W₂ fun r c => if r = c then 1 else 0)

/-- **A placed rank-one projection fixing the density of a spinor fixes the spinor**: if the operator of the placed
density of a homogeneous vector `φ` times the operator `F F^*` is `F F^*`, and `F` is not zero, the plain projection
onto `φ` on the middle positions fixes `F`. -/
theorem hullFix_of_placed (W₁ M W₂ : List (Fin G.pieces)) (φ : List ℕ → ℂ)
    (hφ : Spinor.Homogeneous G.parity (fun w : WordIdx G.spin M => φ (wordIdxNats w)))
    (F : List ℕ → ℂ) (s₀ : WordIdx G.spin (W₁ ++ M ++ W₂)) (hs₀ : F (wordIdxNats s₀) ≠ 0)
    (hfix : opOf (parity := G.parity) (W₁ ++ M ++ W₂) (placedVec W₁ M W₂ φ) *
        Matrix.vecMulVec (fun s => F (wordIdxNats s)) (star fun s => F (wordIdxNats s)) =
      Matrix.vecMulVec (fun s => F (wordIdxNats s)) (star fun s => F (wordIdxNats s))) :
    HullFix G.spin G.parity (W₁ ++ M ++ W₂) F W₁.length M.length := by
  refine ⟨φ, by rw [wword_append_mid]; exact hφ, 1, one_ne_zero, fun s => ?_⟩
  have e := congrFun (congrFun hfix s) s₀
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply] at e
  have e' : ∑ s' : WordIdx G.spin (W₁ ++ M ++ W₂),
      opOf (parity := G.parity) (W₁ ++ M ++ W₂) (placedVec W₁ M W₂ φ) s s' * F (wordIdxNats s') =
        F (wordIdxNats s) := by
    refine mul_right_cancel₀ (star_ne_zero.mpr hs₀) ?_
    rw [Finset.sum_mul, ← e]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [one_mul, ← e', wword_append_mid]
  unfold winProj
  have hm := sum_mid W₁ M W₂ s fun w => star (φ w) * F (repL (wordIdxNats s) W₁.length M.length w)
  rw [← hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  unfold placedVec
  rw [opOf_placed W₁ M W₂ φ hφ s s']
  split_ifs with h
  · have hlen : W₁.length + M.length ≤ (wordIdxNats s').length := by
      rw [length_nats]
      simp
    have hc : repL (wordIdxNats s) W₁.length M.length (winL (wordIdxNats s') W₁.length M.length) =
        wordIdxNats s' := by
      unfold repL
      rw [h.1, h.2]
      exact repL_split hlen
    rw [hc]
    ring
  · simp

/-- **Placed rank-one projections fixing the density of a spinor at the hulls of a built family give its block
form** (Section 15): for every nonempty group a decomposition of the word at its hull, a homogeneous vector of the hull
word, and the fixing identity of the operators. -/
theorem blockForm_of_placed {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps) (U : List (Fin G.pieces))
    (hU : U.length = n) (F : List ℕ → ℂ) (s₀ : WordIdx G.spin U) (hs₀ : F (wordIdxNats s₀) ≠ 0)
    (hulls : ∀ q ∈ ps, q ≠ [] → ∃ (W₁ M W₂ : List (Fin G.pieces)) (_ : U = W₁ ++ M ++ W₂) (φ : List ℕ → ℂ),
      W₁.length = lo q ∧ M.length = len q ∧
        Spinor.Homogeneous G.parity (fun w : WordIdx G.spin M => φ (wordIdxNats w)) ∧
        opOf (parity := G.parity) (W₁ ++ M ++ W₂) (placedVec W₁ M W₂ φ) *
            Matrix.vecMulVec (fun s => F (wordIdxNats s)) (star fun s => F (wordIdxNats s)) =
          Matrix.vecMulVec (fun s => F (wordIdxNats s)) (star fun s => F (wordIdxNats s))) :
    BlockForm G.spin G.parity U ps F := by
  refine exists_blockForm G.spin G.parity hB U hU F fun q hq hq0 => ?_
  obtain ⟨W₁, M, W₂, hW, φ, h1, h2, hφ, hfix⟩ := hulls q hq hq0
  subst hW
  rw [← h1, ← h2]
  exact hullFix_of_placed W₁ M W₂ φ hφ F s₀ hs₀ hfix

end HullProduct

end SymPlGH.Evaluation.Odd.Record
