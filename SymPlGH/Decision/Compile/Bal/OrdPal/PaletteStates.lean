module

public import SymPlGH.Decision.Compile.Bal.OrdPal.PaletteHosts
public import SymPlGH.Decision.Compile.Bal.OrdPal.Gen

@[expose] public section

attribute [local simp] Function.swap

/-!
# The primitive states of the palette as hosts in the class chart

Section 43 (both sorts have their coordinate cups and caps, since the two matching
products give the cups by adjoint and unit, so all adjoints and bends are native; the
primitive states `σ_p = (1 ⊗ p) cup`) and Section 17.

The primitive state of a generator of the palette, or of its adjoint, on the right-nested word of its sorts
(`wR`), is a class matrix (`palClassState`). Each is a composite of the generators in class coordinates. The
cups are the adjoints of the matching products applied to the unit (`clsCup_eq`). Three equal classes are a
product split applied to a cup (`clsDelta3_eq`). The states of one and two legs carry an inverse unitor
(`clsLeg1_eq`, `clsLeg2_eq`). The adjoint of a state is bent by cups: by one cup for one leg
(`clsConjLeg_eq`), by two nested cups for two legs (`clsTransp_eq`). Every primitive state of a palette with
unit cups and unit factor of `X X → A` is one of these composites (`palClassState_mu_false`, …). Hence, for a
closed family containing the hosts of the generators (`PalHosts`) and of the weights, every primitive state has
its host in the family (`hostIn_palClassState`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity
open scoped BigOperators Kronecker

/-- The right-nested word of a list of sorts. -/
@[reducible] def wR : List Bool → Word Bool
  | [] => .empty
  | s :: ss => .tensor (.letter s) (wR ss)

variable {n : ℕ}

/-- The class list of an index of the class word of a list of sorts. -/
def toListR : (ss : List Bool) → Index (cdim n) (classWord (wR ss)) → List (Fin n)
  | [], _ => []
  | _ :: ss, z => z.1 :: toListR ss z.2

/-- **The primitive state of a palette generator in class coordinates.** -/
def palClassState (P : PalData (Fin n)) (g : Gen) (adj : Bool) :
    Word.Mat (cdim n) (classWord .empty) (classWord (wR ((g.srcA adj).reverse ++ g.tgtA adj))) :=
  fun z _ => sigmaA P g adj (toListR _ z) []

/-! ### Cups, unitors and states of several legs in class coordinates -/

/-- The identity of the class letter. -/
abbrev cls1 (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := 1

/-- The coordinate cup `Σ_C e_C ⊗ e_C`. -/
def clsCup (n : ℕ) : Matrix (Fin n × Fin n) Unit ℂ := fun p _ => if p.1 = p.2 then 1 else 0

/-- The split of a class in class coordinates, `e_C ↦ e_C ⊗ e_C`: the adjoint of the products. -/
def clsSplit (n : ℕ) : Matrix (Fin n × Fin n) (Fin n) ℂ := fun p C => if p.1 = C ∧ p.2 = C then 1 else 0

/-- The conjugate transpose of the class product is the class split. -/
theorem clsProd_conj : (clsProd n)ᴴ = clsSplit n := by
  ext p C
  simp only [conjTranspose_apply, clsProd, clsSplit]
  split_ifs <;> simp

/-- **The cups are the adjoints of the matching products applied to the unit.** -/
theorem clsCup_eq : clsCup n = clsSplit n * clsUnit n := by
  ext ⟨a, b⟩ u
  simp only [clsCup, clsSplit, clsUnit, Matrix.mul_apply, mul_one]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst h
      simp
    · simp [h, Ne.symm h]
  · intro C _ hC
    simp [Ne.symm hC]
  · simp

/-- The inverse left unitor of the class letter. -/
def unitLInv (n : ℕ) : Matrix (Unit × Fin n) (Fin n) ℂ := ofEquiv (Equiv.uniqueProd (Fin n) Unit).symm

/-- The inverse right unitor of the class letter. -/
def unitRInv (n : ℕ) : Matrix (Fin n × Unit) (Fin n) ℂ := ofEquiv (Equiv.prodUnique (Fin n) Unit).symm

/-- Three equal classes, on the right-nested class word of three letters. -/
def clsDelta3 (n : ℕ) : Matrix (Fin n × (Fin n × (Fin n × Unit))) Unit ℂ :=
  fun z _ => if z.1 = z.2.1 ∧ z.1 = z.2.2.1 then 1 else 0

/-- **Three equal classes** are a product split applied to a cup. -/
theorem clsDelta3_eq :
    clsDelta3 n = (cls1 n ⊗ₖ (cls1 n ⊗ₖ unitRInv n)) * ((cls1 n ⊗ₖ clsSplit n) * clsCup n) := by
  ext ⟨z0, z1, z2, u⟩ v
  simp [clsDelta3, unitRInv, clsSplit, clsCup, Matrix.mul_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, ite_and]
  split_ifs <;> simp_all

/-- A state of one leg on the right-nested class word. -/
def clsLeg1 (w : Fin n → ℂ) : Matrix (Fin n × Unit) Unit ℂ := fun z _ => w z.1

/-- The one-leg state `clsLeg1 w` is the inverse right unitor applied to the class state of `w`. -/
theorem clsLeg1_eq (w : Fin n → ℂ) : clsLeg1 w = unitRInv n * clsState w := by
  ext ⟨z, u⟩ v
  simp [clsLeg1, unitRInv, clsState, Matrix.mul_apply]

/-- A state of two legs on the right-nested class word. -/
def clsLeg2 (M : Matrix (Fin n × Fin n) Unit ℂ) : Matrix (Fin n × (Fin n × Unit)) Unit ℂ :=
  fun z _ => M (z.1, z.2.1) ()

/-- The two-leg state of `M` is `M` followed by the class identity tensored with the inverse right
    unitor. -/
theorem clsLeg2_eq (M : Matrix (Fin n × Fin n) Unit ℂ) : clsLeg2 M = (cls1 n ⊗ₖ unitRInv n) * M := by
  ext ⟨z0, z1, u⟩ v
  simp [clsLeg2, unitRInv, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The conjugate of a state of one leg. -/
def clsConjLeg (w : Fin n → ℂ) : Matrix (Fin n × Unit) Unit ℂ := fun z _ => star (w z.1)

/-- **The conjugate of a state of one leg** is its adjoint bent by a cup. -/
theorem clsConjLeg_eq (w : Fin n → ℂ) :
    clsConjLeg w = unitRInv n * (ofEquiv (Equiv.uniqueProd (Fin n) Unit) * (((clsState w)ᴴ ⊗ₖ cls1 n) * clsCup n)) := by
  ext ⟨z, u⟩ v
  simp [clsConjLeg, unitRInv, clsState, clsCup, Matrix.mul_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  rw [Finset.sum_eq_single z]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- The transpose of a state of two legs: `Σ conj M(a, b) e_b ⊗ e_a`. -/
def clsTransp (M : Matrix (Fin n × Fin n) Unit ℂ) : Matrix (Fin n × Fin n) Unit ℂ :=
  fun p _ => star (M (p.2, p.1) ())

/-- **The transpose of a state of two legs** is its adjoint bent by two nested cups. -/
theorem clsTransp_eq (M : Matrix (Fin n × Fin n) Unit ℂ) :
    clsTransp M =
      ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
        ((Mᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
            ((cls1 n ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
              ((cls1 n ⊗ₖ (clsCup n ⊗ₖ cls1 n)) * ((cls1 n ⊗ₖ unitLInv n) * clsCup n))))) := by
  ext ⟨b, a⟩ v
  simp [clsTransp, unitLInv, clsCup, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ofEquiv_adj, ite_and]

/-! ### The hosts of the composites -/

/-- **The hosts of the generators of the palette in a closed family**: the unit of `A`, COPY, the range
projection of `X`, the left action and the split on `X`, the pairing `Z` of `X` with itself and the edge
state on `X X`, at a unit vector `φ`. -/
structure PalHosts (D : TriangleData n) (φ : Fin n → ℂ) (S : ClosedMaps (cdim n)) : Prop where
  norm : ∑ b, star (φ b) * φ b = 1
  unit : (fun _ _ => (1 : ℂ) : Word.Mat (cdim n) .empty (.letter ())) ∈ S.S .empty (.letter ())
  copy : SymPlGH.Evaluation.Frames.copyMatrix (Fin n) ∈ S.S (.letter ()) (.tensor (.letter ()) (.letter ()))
  range : chartRange D φ (.letter true) ∈ S.S (hostWord (.letter true)) (hostWord (.letter true))
  leftAct : leftActTilde (n := n) ∈ S.S (.tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
    (.tensor (.letter ()) (.letter ()))
  split : splitTilde D φ ∈ S.S (.tensor (.letter ()) (.letter ()))
    (.tensor (.tensor (.letter ()) (.letter ())) (.letter ()))
  pair : classLeftAct (n := n) * (oddIso D φ ⊗ₖ oddIso D φ)ᴴ ∈
    S.S (.tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ()))) (.letter ())
  edge : (oddIso D φ ⊗ₖ oddIso D φ) * clsEdge D ∈
    S.S .empty (.tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))

section Hosts

variable {D : TriangleData n} {φ : Fin n → ℂ} {S : ClosedMaps (cdim n)}

/-- The class product is a host map. -/
theorem hostIn_clsProd (H : PalHosts D φ S) (b c : Bool) :
    HostIn D φ S (v := .tensor (.letter b) (.letter c)) (w := .letter (xor b c)) (clsProd n) := by
  cases b <;> cases c
  · exact hostIn_clsProd_AA H.copy
  · exact hostIn_clsProd_AX H.norm H.range H.leftAct
  · exact hostIn_clsProd_XA H.split
  · exact hostIn_clsProd_XX H.pair

/-- The class split is a host map. -/
theorem hostIn_clsSplit (H : PalHosts D φ S) (b c : Bool) :
    HostIn D φ S (v := .letter (xor b c)) (w := .tensor (.letter b) (.letter c)) (clsSplit n) := by
  rw [← clsProd_conj]
  exact (HostIn.conjTranspose (hostIn_clsProd H b c) :)

/-- The class cup is a host map. -/
theorem hostIn_clsCup (H : PalHosts D φ S) (s : Bool) :
    HostIn D φ S (v := .empty) (w := .tensor (.letter s) (.letter s)) (clsCup n) := by
  rw [clsCup_eq]
  cases s
  · exact (HostIn.mul H.norm (hostIn_clsUnit H.unit) (hostIn_clsSplit H false false) :)
  · exact (HostIn.mul H.norm (hostIn_clsUnit H.unit) (hostIn_clsSplit H true true) :)

/-- The class identity is a host map. -/
theorem hostIn_cls1 (H : PalHosts D φ S) (s : Bool) : HostIn D φ S (v := .letter s) (w := .letter s) (cls1 n) :=
  hostIn_one H.range (.letter s)

/-- The inverse left unit map is a host map. -/
theorem hostIn_unitLInv (H : PalHosts D φ S) (s : Bool) :
    HostIn D φ S (v := .letter s) (w := .tensor .empty (.letter s)) (unitLInv n) := by
  have h := HostIn.conjTranspose (hostIn_unitL H.range (.letter s))
  rw [ofEquiv_adj] at h
  exact h

/-- The inverse right unit map is a host map. -/
theorem hostIn_unitRInv (H : PalHosts D φ S) (s : Bool) :
    HostIn D φ S (v := .letter s) (w := .tensor (.letter s) .empty) (unitRInv n) := by
  have h := HostIn.conjTranspose (hostIn_unitR H.range (.letter s))
  rw [ofEquiv_adj] at h
  exact h

/-- The three-legged class delta is a host map when the signs match. -/
theorem hostIn_clsDelta3 (H : PalHosts D φ S) (a b c : Bool) (h : xor b c = a) :
    HostIn D φ S (v := .empty) (w := wR [a, b, c]) (clsDelta3 n) := by
  rw [clsDelta3_eq]
  subst h
  have h1 : HostIn D φ S (v := .tensor (.letter (xor b c)) (.letter (xor b c)))
      (w := .tensor (.letter (xor b c)) (.tensor (.letter b) (.letter c))) (cls1 n ⊗ₖ clsSplit n) :=
    HostIn.kronecker (hostIn_cls1 H _) (hostIn_clsSplit H b c)
  have h2 : HostIn D φ S (v := .tensor (.letter (xor b c)) (.tensor (.letter b) (.letter c)))
      (w := wR [xor b c, b, c]) (cls1 n ⊗ₖ (cls1 n ⊗ₖ unitRInv n)) :=
    HostIn.kronecker (hostIn_cls1 H _) (HostIn.kronecker (hostIn_cls1 H _) (hostIn_unitRInv H c))
  exact (HostIn.mul H.norm (HostIn.mul H.norm (hostIn_clsCup H _) h1) h2 :)

/-- The one-leg state of a host state is a host map. -/
theorem hostIn_clsLeg1 (H : PalHosts D φ S) (s : Bool) (w : Fin n → ℂ)
    (hw : HostIn D φ S (v := .empty) (w := .letter s) (clsState w)) :
    HostIn D φ S (v := .empty) (w := wR [s]) (clsLeg1 w) := by
  rw [clsLeg1_eq]
  exact (HostIn.mul H.norm hw (hostIn_unitRInv H s) :)

/-- The two-leg state of a host map is a host map. -/
theorem hostIn_clsLeg2 (H : PalHosts D φ S) (s t : Bool) {M : Matrix (Fin n × Fin n) Unit ℂ}
    (hM : HostIn D φ S (v := .empty) (w := .tensor (.letter s) (.letter t)) M) :
    HostIn D φ S (v := .empty) (w := wR [s, t]) (clsLeg2 M) := by
  rw [clsLeg2_eq]
  exact (HostIn.mul H.norm hM (HostIn.kronecker (hostIn_cls1 H s) (hostIn_unitRInv H t)) :)

/-- The conjugate leg of a host state is a host map. -/
theorem hostIn_clsConjLeg (H : PalHosts D φ S) (s : Bool) (w : Fin n → ℂ)
    (hw : HostIn D φ S (v := .empty) (w := .letter s) (clsState w)) :
    HostIn D φ S (v := .empty) (w := wR [s]) (clsConjLeg w) := by
  rw [clsConjLeg_eq]
  have h1 : HostIn D φ S (v := .tensor (.letter s) (.letter s)) (w := .tensor .empty (.letter s))
      ((clsState w)ᴴ ⊗ₖ cls1 n) :=
    HostIn.kronecker (HostIn.conjTranspose hw) (hostIn_cls1 H s)
  exact (HostIn.mul H.norm (HostIn.mul H.norm (HostIn.mul H.norm (hostIn_clsCup H s) h1)
    (hostIn_unitL H.range (.letter s))) (hostIn_unitRInv H s) :)

/-- The transpose of a host two-letter state is a host map. -/
theorem hostIn_clsTransp (H : PalHosts D φ S) (s t : Bool) {M : Matrix (Fin n × Fin n) Unit ℂ}
    (hM : HostIn D φ S (v := .empty) (w := .tensor (.letter s) (.letter t)) M) :
    HostIn D φ S (v := .empty) (w := .tensor (.letter t) (.letter s)) (clsTransp M) := by
  rw [clsTransp_eq]
  have g2 : HostIn D φ S (v := .tensor (.letter s) (.letter s))
      (w := .tensor (.letter s) (.tensor .empty (.letter s))) (cls1 n ⊗ₖ unitLInv n) :=
    HostIn.kronecker (hostIn_cls1 H s) (hostIn_unitLInv H s)
  have g3 : HostIn D φ S (v := .tensor (.letter s) (.tensor .empty (.letter s)))
      (w := .tensor (.letter s) (.tensor (.tensor (.letter t) (.letter t)) (.letter s)))
      (cls1 n ⊗ₖ (clsCup n ⊗ₖ cls1 n)) :=
    HostIn.kronecker (hostIn_cls1 H s) (HostIn.kronecker (hostIn_clsCup H t) (hostIn_cls1 H s))
  have g4 : HostIn D φ S (v := .tensor (.letter s) (.tensor (.tensor (.letter t) (.letter t)) (.letter s)))
      (w := .tensor (.letter s) (.tensor (.letter t) (.tensor (.letter t) (.letter s))))
      (cls1 n ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) :=
    HostIn.kronecker (hostIn_cls1 H s) (hostIn_assoc H.range (.letter t) (.letter t) (.letter s))
  have g5 : HostIn D φ S (v := .tensor (.letter s) (.tensor (.letter t) (.tensor (.letter t) (.letter s))))
      (w := .tensor (.tensor (.letter s) (.letter t)) (.tensor (.letter t) (.letter s)))
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ :=
    HostIn.conjTranspose (hostIn_assoc H.range (.letter s) (.letter t) (.tensor (.letter t) (.letter s)))
  have g6 : HostIn D φ S (v := .tensor (.tensor (.letter s) (.letter t)) (.tensor (.letter t) (.letter s)))
      (w := .tensor .empty (.tensor (.letter t) (.letter s)))
      (Mᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) :=
    HostIn.kronecker (HostIn.conjTranspose hM) (hostIn_one H.range (.tensor (.letter t) (.letter s)))
  exact (HostIn.mul H.norm (HostIn.mul H.norm (HostIn.mul H.norm (HostIn.mul H.norm (HostIn.mul H.norm
    (HostIn.mul H.norm (hostIn_clsCup H s) g2) g3) g4) g5) g6)
    (hostIn_unitL H.range (.tensor (.letter t) (.letter s))) :)

end Hosts

/-! ### The primitive states as composites -/

section Identities

variable (P : PalData (Fin n))

/-- When the diagonal of the edge matrix is one, every colour weight is one. -/
theorem cw_eq_one (hH1 : ∀ c, P.H c c = 1) (s : Bool) (c : Fin n) : cw P s c = 1 := by
  cases s
  · rfl
  · exact hH1 c

/-- Rewriting the indicator of `b = c ∧ a = c` as that of `a = b ∧ a = c`. -/
theorem ite_eq_three (a b c : Fin n) :
    (if b = c ∧ a = c then (1 : ℂ) else 0) = if a = b ∧ a = c then 1 else 0 := by
  by_cases h : a = b ∧ a = c
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm.trans h.2, h.2⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.trans h'.1.symm, h'.2⟩]

/-- Rewriting the indicator of `b = a ∧ c = a` as that of `a = b ∧ a = c`. -/
theorem ite_eq_three' (a b c : Fin n) :
    (if b = a ∧ c = a then (1 : ℂ) else 0) = if a = b ∧ a = c then 1 else 0 := by
  by_cases h : a = b ∧ a = c
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1.symm, h'.2.symm⟩]

/-- The indicator of `b = a` is the indicator of `a = b`. -/
theorem ite_eq_swap (a b : Fin n) : (if b = a then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

variable (hH1 : ∀ c, P.H c c = 1)

include hH1

/-- When all multiplicities are one, the class state of a product generator is the triple delta. -/
theorem palClassState_mu_false (hm : ∀ a, P.m a = 1) (r s : Bool) :
    palClassState P (.mu r s) false = clsDelta3 n := by
  ext ⟨z0, z1, z2, u⟩ v
  show (if z1 = z2 ∧ z0 = z2 then (if r && s then P.m z2 else 1) else 0) * (cw P r z1 * (cw P s z0 * 1)) =
    if z0 = z1 ∧ z0 = z2 then 1 else 0
  simp only [hm, ite_self, cw_eq_one P hH1, mul_one]
  exact ite_eq_three z0 z1 z2

/-- When all multiplicities are one, the adjoint class state of a product generator is the triple
    delta. -/
theorem palClassState_mu_true (hm : ∀ a, P.m a = 1) (r s : Bool) :
    palClassState P (.mu r s) true = clsDelta3 n := by
  ext ⟨z0, z1, z2, u⟩ v
  show star (if z1 = z0 ∧ z2 = z0 then (if r && s then P.m z0 else 1) else 0) * (cw P (xor r s) z0 * 1) =
    if z0 = z1 ∧ z0 = z2 then 1 else 0
  simp only [hm, ite_self, cw_eq_one P hH1, mul_one, apply_ite star, star_one, star_zero]
  exact ite_eq_three' z0 z1 z2

/-- The class state of the unit generator is the one-leg all-ones state. -/
theorem palClassState_eta_false : palClassState P .eta false = clsLeg1 fun _ => 1 := by
  ext ⟨z0, u⟩ v
  show (1 : ℂ) * 1 = 1
  rw [mul_one]

/-- The adjoint class state of the unit generator is the one-leg all-ones state. -/
theorem palClassState_eta_true : palClassState P .eta true = clsLeg1 fun _ => 1 := by
  ext ⟨z0, u⟩ v
  show star (1 : ℂ) * (cw P false z0 * 1) = 1
  rw [star_one, cw_eq_one P hH1, mul_one, mul_one]

/-- The class state of the edge generator is the two-leg class edge. -/
theorem palClassState_edge_false {D : TriangleData n} (hHD : P.H = D.H) :
    palClassState P .edge false = clsLeg2 (clsEdge D) := by
  ext ⟨z0, z1, u⟩ v
  show P.H z0 z1 * 1 = D.H z0 z1
  rw [hHD, mul_one]

/-- The adjoint class state of the edge generator is the two-leg transposed class edge. -/
theorem palClassState_edge_true {D : TriangleData n} (hHD : P.H = D.H) :
    palClassState P .edge true = clsLeg2 (clsTransp (clsEdge D)) := by
  ext ⟨z0, z1, u⟩ v
  show star (P.H z1 z0) * (cw P true z1 * (cw P true z0 * 1)) = star (D.H z1 z0)
  rw [cw_eq_one P hH1, cw_eq_one P hH1, mul_one, mul_one, mul_one, hHD]

/-- The class state of an identity generator is the two-leg class cup. -/
theorem palClassState_id_false (x : Bool) : palClassState P (.id x) false = clsLeg2 (clsCup n) := by
  ext ⟨z0, z1, u⟩ v
  show (if z0 = z1 then (1 : ℂ) else 0) * (cw P x z0 * 1) = if z0 = z1 then 1 else 0
  rw [cw_eq_one P hH1, mul_one, mul_one]

/-- The adjoint class state of an identity generator is the two-leg class cup. -/
theorem palClassState_id_true (x : Bool) : palClassState P (.id x) true = clsLeg2 (clsCup n) := by
  ext ⟨z0, z1, u⟩ v
  show star (if z1 = z0 then (1 : ℂ) else 0) * (cw P x z0 * 1) = if z0 = z1 then 1 else 0
  rw [cw_eq_one P hH1, mul_one, mul_one, apply_ite star, star_one, star_zero]
  exact ite_eq_swap z0 z1

/-- The class state of the weight generator `k` is the one-leg state of the weight `w k`. -/
theorem palClassState_wt_false (k : ℕ) : palClassState P (.wt k) false = clsLeg1 (P.w k) := by
  ext ⟨z0, u⟩ v
  show P.w k z0 * 1 = P.w k z0
  rw [mul_one]

/-- The adjoint class state of the weight generator `k` is the conjugate one-leg state of `w k`. -/
theorem palClassState_wt_true (k : ℕ) : palClassState P (.wt k) true = clsConjLeg (P.w k) := by
  ext ⟨z0, u⟩ v
  show star (P.w k z0) * (cw P (par k) z0 * 1) = star (P.w k z0)
  rw [cw_eq_one P hH1, mul_one, mul_one]

end Identities

/-! ### The hosts of the primitive states -/

section PalHostsMain

variable {D : TriangleData n} {φ : Fin n → ℂ} {S : ClosedMaps (cdim n)}

/-- **Every primitive state of the palette has its host in the family** (Section 43: all adjoints and bends
are native): for a palette with the edge of `D` (hence unit cups) and unit factor of `X X → A`, when the hosts of
the generators lie in the family and the weight of every weight generator does. -/
theorem hostIn_palClassState (H : PalHosts D φ S) (P : PalData (Fin n)) (hHD : P.H = D.H)
    (hm : ∀ a, P.m a = 1) (g : Gen) (adj : Bool)
    (hw : ∀ k, g = .wt k → HostIn D φ S (v := .empty) (w := .letter (par k)) (clsState (P.w k))) :
    HostIn D φ S (v := .empty) (w := wR ((g.srcA adj).reverse ++ g.tgtA adj)) (palClassState P g adj) := by
  have hH1 : ∀ c, P.H c c = 1 := fun c => by rw [hHD]; exact D.diagonal_one c
  cases g with
  | mu r s =>
    cases adj
    · rw [palClassState_mu_false P hH1 hm]
      exact (hostIn_clsDelta3 H s r (xor r s) (by cases r <;> cases s <;> rfl) :)
    · rw [palClassState_mu_true P hH1 hm]
      exact (hostIn_clsDelta3 H (xor r s) r s rfl :)
  | eta =>
    cases adj
    · rw [palClassState_eta_false P hH1]
      exact (hostIn_clsLeg1 H false (fun _ => 1) (hostIn_clsUnit H.unit) :)
    · rw [palClassState_eta_true P hH1]
      exact (hostIn_clsLeg1 H false (fun _ => 1) (hostIn_clsUnit H.unit) :)
  | edge =>
    cases adj
    · rw [palClassState_edge_false P hH1 hHD]
      exact (hostIn_clsLeg2 H true true (hostIn_clsEdge H.edge) :)
    · rw [palClassState_edge_true P hH1 hHD]
      exact (hostIn_clsLeg2 H true true (hostIn_clsTransp H true true (hostIn_clsEdge H.edge)) :)
  | wt k =>
    cases adj
    · rw [palClassState_wt_false P hH1]
      exact (hostIn_clsLeg1 H (par k) (P.w k) (hw k rfl) :)
    · rw [palClassState_wt_true P hH1]
      exact (hostIn_clsConjLeg H (par k) (P.w k) (hw k rfl) :)
  | id x =>
    cases adj
    · rw [palClassState_id_false P hH1]
      exact (hostIn_clsLeg2 H x x (hostIn_clsCup H x) :)
    · rw [palClassState_id_true P hH1]
      exact (hostIn_clsLeg2 H x x (hostIn_clsCup H x) :)

end PalHostsMain

end SymPlGH.Decision.Compile.Bal.OrdPal
