module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LeafLine
public import SymPlGH.Evaluation.Ordinary.FramePlace
public import SymPlGH.Evaluation.Ordinary.Palette.LiftReps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The palette states of the ordinary line are represented in the class library

Section 43 (the encoding is an isometry and actual up to scale by the conjugate weight, so every primitive
state of the rows is actual up to scale), Section 43 (the tested palette in the class chart) and Section 17
(the coupons are diagrams of the class library up to known scalars).

A class map has a represented host (`HostRep`) when its host in the class chart (`hostOf`) is a multiple of the
reading of a diagram of the library alphabet (`LibRep`). Represented hosts are closed under products, adjoints,
tensor products and scalars and contain the coherence maps (`HostRep.mul`, `hostRep_assoc`, ...), so the composites
of the closed families (`hostIn_palClassState`) apply to them: when the hosts of the generators are represented
(`PalReps`), every primitive state of the palette has a represented host (`hostRep_palClassState`), and every encoded
literal slot, the host of a primitive state (`palSlotEnc_eq_hostOf`), is represented (`palSlotEnc_rep`).

At an ordinary lift with a reference odd residue `r₀ < h` of nonzero moment the generators are represented in the
class library (`framePalReps`): COPY, the unit and the COPY product on the class strand of `X` are structural
(`leftActTilde_rep`), the split, the pairing of `X` with itself and the edge state are placed, and the range of `X`
is `split* split`. The weights of all residues are represented too (`frame_oddWeight_rep`, `frame_evenWeight_rep`,
with the zero state `libRep_zero`). Hence every encoded literal slot is represented (`frame_palSlotEnc_rep`), and
the palette states and the cup of the ordinary line (`linePalStates`, `linePalCup`) are represented, with the literal
values of the palette (`ordLine_palette`): the leaf hypotheses of `ordLine_proj`. They are also generated in the
alphabet of the frame (`linePalStates_mem`, `linePalCup_mem`), so the palette leaves are both represented and
generated (`ordLine_frame_palette`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Ordinary.Palette PlanarHom SymPlGH
open scoped BigOperators Kronecker

/-! ### Hosts represented in a library -/

section HostRep

variable {n : ℕ} (D : TriangleData n) (φ : Fin n → ℂ) (Lib : OrderedTensorLibrary (Fin n) ℂ)

/-- **The class maps whose host is represented** in a library. -/
def HostRep {v w : Word Bool} (g : Word.Mat (cdim n) (classWord v) (classWord w)) : Prop :=
  LibRep Lib (X := hostWord v) (Y := hostWord w) (hostOf D φ g)

variable {D φ Lib}

/-- The range projections of the charts of all words of sorts are represented when the range of `X` is. -/
theorem chartRange_rep
    (hPX : LibRep Lib (X := hostWord (.letter true)) (Y := hostWord (.letter true)) (chartRange D φ (.letter true))) :
    ∀ w : Word Bool, LibRep Lib (X := hostWord w) (Y := hostWord w) (chartRange D φ w)
  | .empty => by
    have e : chartRange D φ .empty = 1 := by simp [chartRange, chart]
    rw [e]
    exact LibRep.one .empty
  | .letter false => by
    have e : chartRange D φ (.letter false) = 1 := by simp [chartRange, chart]
    rw [e]
    exact LibRep.one (.letter ())
  | .letter true => hPX
  | .tensor v w => by
    first | rw [chartRange, chart, conjTranspose_kronecker, ← mul_kronecker_mul] | (rw [chartRange, chart]; dsimp only; rw [conjTranspose_kronecker, ← mul_kronecker_mul])
    exact (chartRange_rep hPX v).kron (chartRange_rep hPX w)

/-- Represented hosts are closed under products. -/
theorem HostRep.mul (hφ : ∑ b, star (φ b) * φ b = 1) {u v w : Word Bool}
    {g : Word.Mat (cdim n) (classWord u) (classWord v)} {h : Word.Mat (cdim n) (classWord v) (classWord w)}
    (hg : HostRep D φ Lib g) (hh : HostRep D φ Lib h) : HostRep D φ Lib (h * g) := by
  unfold HostRep at *
  rw [hostOf_mul hφ]
  exact hg.comp hh

/-- Represented hosts are closed under adjoints. -/
theorem HostRep.conjTranspose {v w : Word Bool} {g : Word.Mat (cdim n) (classWord v) (classWord w)}
    (hg : HostRep D φ Lib g) : HostRep D φ Lib gᴴ := by
  unfold HostRep at *
  rw [hostOf_conjTranspose]
  exact hg.adj

/-- Represented hosts are closed under tensor products. -/
theorem HostRep.kronecker {v w v' w' : Word Bool} {g : Word.Mat (cdim n) (classWord v) (classWord w)}
    {h : Word.Mat (cdim n) (classWord v') (classWord w')} (hg : HostRep D φ Lib g) (hh : HostRep D φ Lib h) :
    HostRep D φ Lib (v := .tensor v v') (w := .tensor w w') (g ⊗ₖ h) := by
  unfold HostRep at *
  rw [hostOf_kronecker]
  exact hg.kron hh

/-- Represented hosts are closed under scalars. -/
theorem HostRep.smul {v w : Word Bool} {g : Word.Mat (cdim n) (classWord v) (classWord w)} (c : ℂ)
    (hg : HostRep D φ Lib g) : HostRep D φ Lib (c • g) := by
  unfold HostRep at *
  simp only [hostOf, Matrix.mul_smul, Matrix.smul_mul]
  exact hg.smul c

variable (hPX : LibRep Lib (X := hostWord (.letter true)) (Y := hostWord (.letter true))
  (chartRange D φ (.letter true)))
include hPX

/-- The identities have represented hosts. -/
theorem hostRep_one (w : Word Bool) : HostRep D φ Lib (1 : Word.Mat (cdim n) (classWord w) (classWord w)) := by
  unfold HostRep
  rw [hostOf_one]
  exact chartRange_rep hPX w

/-- The associators have represented hosts. -/
theorem hostRep_assoc (u v w : Word Bool) :
    HostRep D φ Lib (v := .tensor (.tensor u v) w) (w := .tensor u (.tensor v w))
      (ofEquiv (Equiv.prodAssoc (Index (cdim n) (classWord u)) (Index (cdim n) (classWord v))
        (Index (cdim n) (classWord w)))) := by
  unfold HostRep hostOf
  simp only [chart]
  rw [kronecker_assoc_ofEquiv, Matrix.mul_assoc]
  exact (chartRange_rep hPX (.tensor (.tensor u v) w)).comp (LibRep.assoc _ _ _)

/-- The left unitors have represented hosts. -/
theorem hostRep_unitL (w : Word Bool) :
    HostRep D φ Lib (v := .tensor .empty w) (w := w)
      (ofEquiv (Equiv.uniqueProd (Index (cdim n) (classWord w)) Unit)) := by
  unfold HostRep hostOf
  rw [uniqueProd_ofEquiv, Matrix.mul_assoc]
  exact (chartRange_rep hPX (.tensor .empty w)).comp (LibRep.unitL _)

/-- The right unitors have represented hosts. -/
theorem hostRep_unitR (w : Word Bool) :
    HostRep D φ Lib (v := .tensor w .empty) (w := w)
      (ofEquiv (Equiv.prodUnique (Index (cdim n) (classWord w)) Unit)) := by
  unfold HostRep hostOf
  rw [prodUnique_ofEquiv, Matrix.mul_assoc]
  exact (chartRange_rep hPX (.tensor w .empty)).comp (LibRep.unitR _)

end HostRep

/-! ### The hosts of the generators of the palette -/

section Generators

variable {n : ℕ} {D : TriangleData n} {φ : Fin n → ℂ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- The unit of `A` has a represented host. -/
theorem hostRep_clsUnit (hu : LibRep Lib (X := .empty) (Y := .letter ())
    (fun _ _ => (1 : ℂ) : Word.Mat (cdim n) .empty (.letter ()))) :
    HostRep D φ Lib (v := .empty) (w := .letter false) (clsUnit n) := by
  have e : hostOf D φ (v := .empty) (w := .letter false) (clsUnit n) = fun _ _ => 1 := by
    ext C u
    simp [hostOf, chart, clsUnit]
  unfold HostRep
  rw [e]
  exact hu

/-- The product `A A → A` has a represented host: the adjoint of COPY. -/
theorem hostRep_clsProd_AA (hcopy : LibRep Lib (X := .letter ()) (Y := .tensor (.letter ()) (.letter ()))
    (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))) :
    HostRep D φ Lib (v := .tensor (.letter false) (.letter false)) (w := .letter false) (clsProd n) := by
  have e : hostOf D φ (v := .tensor (.letter false) (.letter false)) (w := .letter false) (clsProd n) =
      (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))ᴴ := by
    simp only [hostOf, chart, one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext C p
    simp only [clsProd, conjTranspose_apply, SymPlGH.Evaluation.Frames.copyMatrix]
    split_ifs <;> simp
  unfold HostRep
  rw [e]
  exact hcopy.adj

/-- The product `A X → X` has a represented host: the COPY product on the class strand, compressed. -/
theorem hostRep_clsProd_AX (hφ : ∑ b, star (φ b) * φ b = 1)
    (hPX : LibRep Lib (X := hostWord (.letter true)) (Y := hostWord (.letter true))
      (chartRange D φ (.letter true)))
    (hleft : LibRep Lib (X := .tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
      (Y := .tensor (.letter ()) (.letter ())) (leftActTilde (n := n))) :
    HostRep D φ Lib (v := .tensor (.letter false) (.letter true)) (w := .letter true) (clsProd n) := by
  have hc : clsProd n = classLeftAct (n := n) := by
    ext C p
    simp [clsProd, classLeftAct]
  have e : hostOf D φ (v := .tensor (.letter false) (.letter true)) (w := .letter true) (clsProd n) =
      chartRange D φ (.letter true) * leftActTilde (n := n) *
        chartRange D φ (.tensor (.letter false) (.letter true)) := by
    rw [hostOf, hc, ← leftAct_compress D hφ]
    simp only [chartRange, chart, Matrix.mul_assoc]
  unfold HostRep
  rw [e]
  exact (chartRange_rep hPX (.tensor (.letter false) (.letter true))).comp (hleft.comp hPX)

/-- The product `X A → X` has a represented host: the adjoint of the split tilde. -/
theorem hostRep_clsProd_XA (hsplit : LibRep Lib (X := .tensor (.letter ()) (.letter ()))
    (Y := .tensor (.tensor (.letter ()) (.letter ())) (.letter ())) (splitTilde D φ)) :
    HostRep D φ Lib (v := .tensor (.letter true) (.letter false)) (w := .letter true) (clsProd n) := by
  have e : hostOf D φ (v := .tensor (.letter true) (.letter false)) (w := .letter true) (clsProd n) =
      (splitTilde D φ)ᴴ := by
    simp only [hostOf, splitTilde, chart, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext C p
    simp [clsProd, classCopy]
  unfold HostRep
  rw [e]
  exact hsplit.adj

/-- The product `X X → A` has a represented host: the pairing of `X` with itself. -/
theorem hostRep_clsProd_XX (hZ : LibRep Lib
    (X := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ()))) (Y := .letter ())
    (classLeftAct (n := n) * (oddIso D φ ⊗ₖ oddIso D φ)ᴴ)) :
    HostRep D φ Lib (v := .tensor (.letter true) (.letter true)) (w := .letter false) (clsProd n) := by
  have e : hostOf D φ (v := .tensor (.letter true) (.letter true)) (w := .letter false) (clsProd n) =
      classLeftAct (n := n) * (oddIso D φ ⊗ₖ oddIso D φ)ᴴ := by
    simp only [hostOf, chart, Matrix.one_mul]
    congr 1
  unfold HostRep
  rw [e]
  exact hZ

/-- The edge state on `X X` has a represented host. -/
theorem hostRep_clsEdge (hedge : LibRep Lib (X := .empty)
    (Y := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))
    ((oddIso D φ ⊗ₖ oddIso D φ) * clsEdge D)) :
    HostRep D φ Lib (v := .empty) (w := .tensor (.letter true) (.letter true)) (clsEdge D) := by
  unfold HostRep hostOf
  simpa [chart] using hedge

/-- A state of `X` has a represented host when its image in the chart is represented. -/
theorem hostRep_clsState_odd (w : Fin n → ℂ)
    (hodd : LibRep Lib (X := .empty) (Y := .tensor (.letter ()) (.letter ())) (oddIso D φ * clsState w)) :
    HostRep D φ Lib (v := .empty) (w := .letter true) (clsState w) := by
  unfold HostRep hostOf
  simpa [chart] using hodd

/-- A state of `A` has a represented host when it is represented. -/
theorem hostRep_clsState_even (w : Fin n → ℂ)
    (heven : LibRep Lib (X := .empty) (Y := .letter ()) (clsState (n := n) w)) :
    HostRep D φ Lib (v := .empty) (w := .letter false) (clsState w) := by
  unfold HostRep hostOf
  simpa [chart] using heven

end Generators

/-! ### The primitive states of the palette -/

section Composites

variable {n : ℕ}

/-- **The represented hosts of the generators of the palette**: the unit of `A`, COPY, the range projection of `X`,
the left action and the split on `X`, the pairing of `X` with itself and the edge state on `X X`, at a unit vector
`φ`. -/
structure PalReps (D : TriangleData n) (φ : Fin n → ℂ) (Lib : OrderedTensorLibrary (Fin n) ℂ) : Prop where
  norm : ∑ b, star (φ b) * φ b = 1
  unit : LibRep Lib (X := .empty) (Y := .letter ()) (fun _ _ => (1 : ℂ) : Word.Mat (cdim n) .empty (.letter ()))
  copy : LibRep Lib (X := .letter ()) (Y := .tensor (.letter ()) (.letter ()))
    (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))
  range : LibRep Lib (X := hostWord (.letter true)) (Y := hostWord (.letter true)) (chartRange D φ (.letter true))
  leftAct : LibRep Lib (X := .tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
    (Y := .tensor (.letter ()) (.letter ())) (leftActTilde (n := n))
  split : LibRep Lib (X := .tensor (.letter ()) (.letter ()))
    (Y := .tensor (.tensor (.letter ()) (.letter ())) (.letter ())) (splitTilde D φ)
  pair : LibRep Lib (X := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))
    (Y := .letter ()) (classLeftAct (n := n) * (oddIso D φ ⊗ₖ oddIso D φ)ᴴ)
  edge : LibRep Lib (X := .empty)
    (Y := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))
    ((oddIso D φ ⊗ₖ oddIso D φ) * clsEdge D)

variable {D : TriangleData n} {φ : Fin n → ℂ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- The balanced products of all sorts have represented hosts. -/
theorem hostRep_clsProd (H : PalReps D φ Lib) (b c : Bool) :
    HostRep D φ Lib (v := .tensor (.letter b) (.letter c)) (w := .letter (xor b c)) (clsProd n) := by
  cases b <;> cases c
  · exact hostRep_clsProd_AA H.copy
  · exact hostRep_clsProd_AX H.norm H.range H.leftAct
  · exact hostRep_clsProd_XA H.split
  · exact hostRep_clsProd_XX H.pair

/-- The splits of all sorts have represented hosts. -/
theorem hostRep_clsSplit (H : PalReps D φ Lib) (b c : Bool) :
    HostRep D φ Lib (v := .letter (xor b c)) (w := .tensor (.letter b) (.letter c)) (clsSplit n) := by
  rw [← clsProd_conj]
  exact (HostRep.conjTranspose (hostRep_clsProd H b c) :)

/-- The coordinate cups of both sorts have represented hosts. -/
theorem hostRep_clsCup (H : PalReps D φ Lib) (s : Bool) :
    HostRep D φ Lib (v := .empty) (w := .tensor (.letter s) (.letter s)) (clsCup n) := by
  rw [clsCup_eq]
  cases s
  · exact (HostRep.mul H.norm (hostRep_clsUnit H.unit) (hostRep_clsSplit H false false) :)
  · exact (HostRep.mul H.norm (hostRep_clsUnit H.unit) (hostRep_clsSplit H true true) :)

/-- The identity of a letter has a represented host. -/
theorem hostRep_cls1 (H : PalReps D φ Lib) (s : Bool) :
    HostRep D φ Lib (v := .letter s) (w := .letter s) (cls1 n) :=
  hostRep_one H.range (.letter s)

/-- The inverse left unitor of a letter has a represented host. -/
theorem hostRep_unitLInv (H : PalReps D φ Lib) (s : Bool) :
    HostRep D φ Lib (v := .letter s) (w := .tensor .empty (.letter s)) (unitLInv n) := by
  have h := HostRep.conjTranspose (hostRep_unitL H.range (.letter s))
  rw [ofEquiv_adj] at h
  exact h

/-- The inverse right unitor of a letter has a represented host. -/
theorem hostRep_unitRInv (H : PalReps D φ Lib) (s : Bool) :
    HostRep D φ Lib (v := .letter s) (w := .tensor (.letter s) .empty) (unitRInv n) := by
  have h := HostRep.conjTranspose (hostRep_unitR H.range (.letter s))
  rw [ofEquiv_adj] at h
  exact h

/-- Three equal classes have a represented host. -/
theorem hostRep_clsDelta3 (H : PalReps D φ Lib) (a b c : Bool) (h : xor b c = a) :
    HostRep D φ Lib (v := .empty) (w := wR [a, b, c]) (clsDelta3 n) := by
  rw [clsDelta3_eq]
  subst h
  have h1 : HostRep D φ Lib (v := .tensor (.letter (xor b c)) (.letter (xor b c)))
      (w := .tensor (.letter (xor b c)) (.tensor (.letter b) (.letter c))) (cls1 n ⊗ₖ clsSplit n) :=
    HostRep.kronecker (hostRep_cls1 H _) (hostRep_clsSplit H b c)
  have h2 : HostRep D φ Lib (v := .tensor (.letter (xor b c)) (.tensor (.letter b) (.letter c)))
      (w := wR [xor b c, b, c]) (cls1 n ⊗ₖ (cls1 n ⊗ₖ unitRInv n)) :=
    HostRep.kronecker (hostRep_cls1 H _) (HostRep.kronecker (hostRep_cls1 H _) (hostRep_unitRInv H c))
  exact (HostRep.mul H.norm (HostRep.mul H.norm (hostRep_clsCup H _) h1) h2 :)

/-- A state of one leg has a represented host when its state does. -/
theorem hostRep_clsLeg1 (H : PalReps D φ Lib) (s : Bool) (w : Fin n → ℂ)
    (hw : HostRep D φ Lib (v := .empty) (w := .letter s) (clsState w)) :
    HostRep D φ Lib (v := .empty) (w := wR [s]) (clsLeg1 w) := by
  rw [clsLeg1_eq]
  exact (HostRep.mul H.norm hw (hostRep_unitRInv H s) :)

/-- A state of two legs has a represented host when its state does. -/
theorem hostRep_clsLeg2 (H : PalReps D φ Lib) (s t : Bool) {M : Matrix (Fin n × Fin n) Unit ℂ}
    (hM : HostRep D φ Lib (v := .empty) (w := .tensor (.letter s) (.letter t)) M) :
    HostRep D φ Lib (v := .empty) (w := wR [s, t]) (clsLeg2 M) := by
  rw [clsLeg2_eq]
  exact (HostRep.mul H.norm hM (HostRep.kronecker (hostRep_cls1 H s) (hostRep_unitRInv H t)) :)

/-- The conjugate of a state of one leg has a represented host when the state does. -/
theorem hostRep_clsConjLeg (H : PalReps D φ Lib) (s : Bool) (w : Fin n → ℂ)
    (hw : HostRep D φ Lib (v := .empty) (w := .letter s) (clsState w)) :
    HostRep D φ Lib (v := .empty) (w := wR [s]) (clsConjLeg w) := by
  rw [clsConjLeg_eq]
  have h1 : HostRep D φ Lib (v := .tensor (.letter s) (.letter s)) (w := .tensor .empty (.letter s))
      ((clsState w)ᴴ ⊗ₖ cls1 n) :=
    HostRep.kronecker (HostRep.conjTranspose hw) (hostRep_cls1 H s)
  exact (HostRep.mul H.norm (HostRep.mul H.norm (HostRep.mul H.norm (hostRep_clsCup H s) h1)
    (hostRep_unitL H.range (.letter s))) (hostRep_unitRInv H s) :)

/-- The transpose of a state of two legs has a represented host when the state does. -/
theorem hostRep_clsTransp (H : PalReps D φ Lib) (s t : Bool) {M : Matrix (Fin n × Fin n) Unit ℂ}
    (hM : HostRep D φ Lib (v := .empty) (w := .tensor (.letter s) (.letter t)) M) :
    HostRep D φ Lib (v := .empty) (w := .tensor (.letter t) (.letter s)) (clsTransp M) := by
  rw [clsTransp_eq]
  have g2 : HostRep D φ Lib (v := .tensor (.letter s) (.letter s))
      (w := .tensor (.letter s) (.tensor .empty (.letter s))) (cls1 n ⊗ₖ unitLInv n) :=
    HostRep.kronecker (hostRep_cls1 H s) (hostRep_unitLInv H s)
  have g3 : HostRep D φ Lib (v := .tensor (.letter s) (.tensor .empty (.letter s)))
      (w := .tensor (.letter s) (.tensor (.tensor (.letter t) (.letter t)) (.letter s)))
      (cls1 n ⊗ₖ (clsCup n ⊗ₖ cls1 n)) :=
    HostRep.kronecker (hostRep_cls1 H s) (HostRep.kronecker (hostRep_clsCup H t) (hostRep_cls1 H s))
  have g4 : HostRep D φ Lib (v := .tensor (.letter s) (.tensor (.tensor (.letter t) (.letter t)) (.letter s)))
      (w := .tensor (.letter s) (.tensor (.letter t) (.tensor (.letter t) (.letter s))))
      (cls1 n ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) :=
    HostRep.kronecker (hostRep_cls1 H s) (hostRep_assoc H.range (.letter t) (.letter t) (.letter s))
  have g5 : HostRep D φ Lib (v := .tensor (.letter s) (.tensor (.letter t) (.tensor (.letter t) (.letter s))))
      (w := .tensor (.tensor (.letter s) (.letter t)) (.tensor (.letter t) (.letter s)))
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ :=
    HostRep.conjTranspose (hostRep_assoc H.range (.letter s) (.letter t) (.tensor (.letter t) (.letter s)))
  have g6 : HostRep D φ Lib (v := .tensor (.tensor (.letter s) (.letter t)) (.tensor (.letter t) (.letter s)))
      (w := .tensor .empty (.tensor (.letter t) (.letter s)))
      (Mᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) :=
    HostRep.kronecker (HostRep.conjTranspose hM) (hostRep_one H.range (.tensor (.letter t) (.letter s)))
  exact (HostRep.mul H.norm (HostRep.mul H.norm (HostRep.mul H.norm (HostRep.mul H.norm (HostRep.mul H.norm
    (HostRep.mul H.norm (hostRep_clsCup H s) g2) g3) g4) g5) g6)
    (hostRep_unitL H.range (.tensor (.letter t) (.letter s))) :)

/-- **Every primitive state of the palette has a represented host** (Section 43: all adjoints and bends are
native, and every primitive state is actual up to scale): for a palette with the edge of `D` and unit
factor of `X X → A`, when the hosts of the generators and of the weights are represented. -/
theorem hostRep_palClassState (H : PalReps D φ Lib) (P : PalData (Fin n)) (hHD : P.H = D.H)
    (hm : ∀ a, P.m a = 1) (g : Gen) (adj : Bool)
    (hw : ∀ k, g = .wt k → HostRep D φ Lib (v := .empty) (w := .letter (par k)) (clsState (P.w k))) :
    HostRep D φ Lib (v := .empty) (w := wR ((g.srcA adj).reverse ++ g.tgtA adj)) (palClassState P g adj) := by
  have hH1 : ∀ c, P.H c c = 1 := fun c => by rw [hHD]; exact D.diagonal_one c
  cases g with
  | mu r s =>
    cases adj
    · rw [palClassState_mu_false P hH1 hm]
      exact (hostRep_clsDelta3 H s r (xor r s) (by cases r <;> cases s <;> rfl) :)
    · rw [palClassState_mu_true P hH1 hm]
      exact (hostRep_clsDelta3 H (xor r s) r s rfl :)
  | eta =>
    cases adj
    · rw [palClassState_eta_false P hH1]
      exact (hostRep_clsLeg1 H false (fun _ => 1) (hostRep_clsUnit H.unit) :)
    · rw [palClassState_eta_true P hH1]
      exact (hostRep_clsLeg1 H false (fun _ => 1) (hostRep_clsUnit H.unit) :)
  | edge =>
    cases adj
    · rw [palClassState_edge_false P hH1 hHD]
      exact (hostRep_clsLeg2 H true true (hostRep_clsEdge H.edge) :)
    · rw [palClassState_edge_true P hH1 hHD]
      exact (hostRep_clsLeg2 H true true (hostRep_clsTransp H true true (hostRep_clsEdge H.edge)) :)
  | wt k =>
    cases adj
    · rw [palClassState_wt_false P hH1]
      exact (hostRep_clsLeg1 H (par k) (P.w k) (hw k rfl) :)
    · rw [palClassState_wt_true P hH1]
      exact (hostRep_clsConjLeg H (par k) (P.w k) (hw k rfl) :)
  | id x =>
    cases adj
    · rw [palClassState_id_false P hH1]
      exact (hostRep_clsLeg2 H x x (hostRep_clsCup H x) :)
    · rw [palClassState_id_true P hH1]
      exact (hostRep_clsLeg2 H x x (hostRep_clsCup H x) :)

end Composites

/-! ### The encoded literal slots -/

section Slots

open SymPlGH.Decision.Diagram SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest
  SymPlGH.Assembly

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hdiag : ∀ a, Lf.core a a = 1)

local notation "κo" => (Lf.rowPhase (repF hr (Nat.pos_of_neZero (nCls c))))⁻¹ ^ ∑ t : Fin (ordDegAt pf c), ordExpAt pf c t

include hdiag in
/-- **Every encoded literal slot of the palette is represented** (Section 43: every primitive state is
actual up to scale) when the hosts of the generators and the weights of the moments are. -/
theorem palSlotEnc_repAt [NeZero (nCls c)] {q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dq : Fin q' ≃ (Fin (ordDegAt pf c) → Fin q)) (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
    (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)
    {T : TriangleData Lr.order} (hT : T.H = Lr.core) {φ : Fin Lr.order → ℂ}
    {Lib : OrderedTensorLibrary (Fin Lr.order) ℂ} (H : PalReps T φ Lib)
    (hodd : ∀ k < ordLAt pf c, par k = true → LibRep Lib (X := .empty) (Y := .tensor (.letter ()) (.letter ()))
      (oddIso T φ * clsState (fun C => liftMoment Lr C k)))
    (heven : ∀ k < ordLAt pf c, par k = false → LibRep Lib (X := .empty) (Y := .letter ())
      (clsState (fun C => liftMoment Lr C k)))
    (i : ℕ) (hi : i < 2 * (ordLAt pf c + 8)) :
    LibRep Lib (X := .empty) (Y := hostWord (wR (palSS i))) (palSlotEncAt pf Lf hL hr hc he Lr dc T φ i) := by
  have hw : ∀ k, genOf (i / 2) = .wt k → HostRep T φ Lib (v := .empty) (w := .letter (par k))
      (clsState ((PalData.ofLift Lr (κo)).w k)) := by
    intro k hk
    have hkl : k < ordLAt pf c := by
      have := genOf_eq_wt hk
      omega
    have e : clsState ((PalData.ofLift Lr (κo)).w k) = (κo) ^ k • clsState (fun C => liftMoment Lr C k) := by
      ext C u
      simp [clsState, PalData.ofLift]
    rw [e]
    refine HostRep.smul _ ?_
    cases hp : par k
    · exact hostRep_clsState_even _ (heven k hkl hp)
    · exact hostRep_clsState_odd _ (hodd k hkl hp)
  have hgen := hostRep_palClassState H (PalData.ofLift Lr (κo)) hT.symm (fun _ => rfl) (genOf (i / 2))
    (decide (i % 2 = 1)) hw
  rw [palSlotEnc_eq_hostOfAt pf Lf hL hr hc he hdiag Lr dq dc hcls hph hcore T φ i]
  exact hgen

end Slots

/-! ### The zero state -/

section Zero

variable {n : ℕ} {D : TriangleData n} {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- **The zero state of every word is represented** in a library with the structural maps. -/
theorem libRep_zero (ok : StructOK D Lib) : ∀ Y : Word Unit, LibRep Lib (X := .empty) (Y := Y) 0
  | .empty => by
    have h := (LibRep.one (Lib := Lib) .empty).smul 0
    rwa [zero_smul] at h
  | .letter () => by
    have h := (unit_rep ok).smul 0
    rwa [zero_smul] at h
  | .tensor Y₁ Y₂ => by
    have h := (LibRep.unitL (Lib := Lib) .empty).adj.comp ((libRep_zero ok Y₁).kron (libRep_zero ok Y₂))
    rwa [Matrix.kronecker_zero, Matrix.zero_mul] at h

/-- **The nested coordinate cup of `m` letters is represented** when the cup is. -/
theorem bendN_eval_libRep {pw : ℕ → Word Unit} {pv : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (pw k)}
    {cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ()))}
    (hcup : LibRep Lib (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup) :
    ∀ m, LibRep Lib (X := .empty) (Y := (bendN m).word pw) ((bendN m).eval pw pv cup)
  | 0 => LibRep.one .empty
  | m + 1 => (hcup.comp ((LibRep.unitR (.letter ())).adj.kron (LibRep.one (.letter ())))).comp
      (((LibRep.one (.letter ())).kron (bendN_eval_libRep hcup m)).kron (LibRep.one (.letter ())))

/-- The coherence onto the right-nested word of the letters is represented. -/
theorem canonD_libRep (W : Word Unit) :
    LibRep Lib (X := W) (Y := canonL (wlistL W))
      ((scalarAlphabet n).read' (canonD (G := (scalarAlphabet n).Gen) W)) := by
  have h := LibRep.read (Lib := Lib) (canonD (G := (libAlphabet Lib).Gen) W)
  rw [libRead, read'_canonD] at h
  rw [read'_canonD]
  exact h

/-- A represented state carried to an equal word is represented. -/
theorem eqIdx_libRep {W W' : Word Unit} (h : W = W') {M : Word.Mat (scalarAlphabet n).dim .empty W'}
    (hM : LibRep Lib (X := .empty) (Y := W') M) :
    LibRep Lib (X := .empty) (Y := W) (ofEquiv (eqIdx (scalarAlphabet n).dim h).symm * M) := by
  subst h
  rw [show (eqIdx (scalarAlphabet n).dim (rfl : W = W)).symm = Equiv.refl _ from rfl, ofEquiv_refl,
    Matrix.one_mul]
  exact hM

/-- **The bent self-pairing of `X` is represented** when the cup of `A` and the encoded cup of `X` are. -/
theorem capXState_libRep {cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ()))}
    {W : Word Unit} (h : canonL (wlistL (.tensor W W)) = canonL (wlistL ((bendN 4).word fun _ => .empty)))
    {w : Word.Mat (scalarAlphabet n).dim .empty W}
    (hcup : LibRep Lib (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hw : LibRep Lib (X := .empty) (Y := W) w) :
    LibRep Lib (X := .empty) (Y := W) (capXState (scalarAlphabet n) cup h w) := by
  have h0 := (bendN_eval_libRep (pw := fun _ => (.empty : Word Unit))
    (pv := fun _ => (0 : Word.Mat (scalarAlphabet n).dim .empty .empty)) hcup 4).comp (canonD_libRep _)
  have h1 := (eqIdx_libRep h h0).comp (canonD_libRep (Lib := Lib) (.tensor W W)).adj
  have h2 := h1.comp ((LibRep.one W).kron hw.adj)
  exact h2.comp (LibRep.unitR W)

/-- A represented state carried to an equal word is represented. -/
theorem libRep_heq_state {Y Y' : Word Unit} (h : Y' = Y) {M : Word.Mat (scalarAlphabet n).dim .empty Y}
    {M' : Word.Mat (scalarAlphabet n).dim .empty Y'} (e : HEq M' M) (hM : LibRep Lib (X := .empty) (Y := Y) M) :
    LibRep Lib (X := .empty) (Y := Y') M' := by
  subst h
  rw [eq_of_heq e]
  exact hM

/-- **The palette leaves are represented** when the palette states and the cup of `A` are. -/
theorem palLeafState_libRepAt {c : SymPlGH.Decision.Run.SheetCode}
    {pv₀ : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (hostWord (wR (palSS k)))}
    {cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpv₀ : ∀ k, LibRep Lib (X := .empty) (Y := hostWord (wR (palSS k))) (pv₀ k))
    (hcup : LibRep Lib (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup) (k : ℕ) :
    LibRep Lib (X := .empty) (Y := palLeafWordAt pf c k) (palLeafStateAt pf (scalarAlphabet n) c pv₀ cup k) := by
  unfold palLeafStateAt palLeafWordAt
  by_cases hk : k = npAt pf c
  · subst hk
    refine libRep_heq_state extWord_eq (extState_heq_eq _ _ _) (capXState_libRep rfl hcup ?_)
    exact eqIdx_libRep _ ((hpv₀ 14).comp (canonD_libRep _))
  · exact libRep_heq_state (extWord_ne hk) (extState_heq_ne _ hk _) (hpv₀ k)

/-- **The COPY product on the class strand of `X` is represented.** -/
theorem leftActTilde_rep (ok : StructOK D Lib) :
    LibRep Lib (X := .tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
      (Y := .tensor (.letter ()) (.letter ())) (leftActTilde (n := n)) := by
  rw [leftActTilde_eq]
  exact (LibRep.assoc (.letter ()) (.letter ()) (.letter ())).adj.comp
    ((copy_rep ok).adj.kron (LibRep.one (.letter ())))

end Zero

/-! ### The palette of an ordinary lift in its class library -/

section Frame

open SymPlGH.Assembly

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)

include scale in
/-- **The hosts of the generators of the palette are represented in the class library** (for Theorem 43.9), in the chart
of the reference field of an odd residue `r₀ < h` with a nonzero moment: COPY and the unit are structural, the split,
the pairing of `X` with itself and the edge state are placed (`splitTildePlace`, `frameSelfPairPlace`,
`frameEdgePlace`), and the range projection of `X` is `split* split`. -/
theorem framePalReps {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    PalReps (triangleDataOfLift L hdiag) (probeRefPhi L r₀) (classLibrary L) where
  norm := probeRefPhi_norm L hW₀
  unit := unit_rep (class_struct_ok L hdiag scale)
  copy := copy_rep (class_struct_ok L hdiag scale)
  range := by
    have hS : LibRep (classLibrary L) (X := .tensor (.letter ()) (.letter ()))
        (Y := .tensor (.tensor (.letter ()) (.letter ())) (.letter ()))
        (splitTilde (triangleDataOfLift L hdiag) (probeRefPhi L r₀)) :=
      LibRep.gen ⟨splitTildePlace L hdiag hr₀ hrh₀ (probeRefNorm_ne_zero L hW₀)⟩
    have e : chartRange (triangleDataOfLift L hdiag) (probeRefPhi L r₀) (.letter true) =
        (splitTilde (triangleDataOfLift L hdiag) (probeRefPhi L r₀))ᴴ *
          splitTilde (triangleDataOfLift L hdiag) (probeRefPhi L r₀) :=
      (splitTilde_gram (triangleDataOfLift L hdiag) (probeRefPhi_norm L hW₀)).symm
    rw [e]
    exact hS.comp hS.adj
  leftAct := leftActTilde_rep (class_struct_ok L hdiag scale)
  split := LibRep.gen ⟨splitTildePlace L hdiag hr₀ hrh₀ (probeRefNorm_ne_zero L hW₀)⟩
  pair := by
    have e : classLeftAct (n := L.order) * (oddIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) ⊗ₖ
          oddIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀))ᴴ =
        (classCopy (n := L.order))ᴴ * ((frameOddChart L hdiag r₀ (probeRefNorm L r₀))ᴴ ⊗ₖ
          (frameOddChart L hdiag r₀ (probeRefNorm L r₀))ᴴ) := by
      rw [conjTranspose_kronecker]
      congr 1
      ext C p
      simp [classLeftAct, classCopy, conjTranspose_apply]
    rw [e]
    exact LibRep.gen ⟨frameSelfPairPlace L hdiag hr₀ hrh₀ (probeRefNorm_ne_zero L hW₀)⟩
  edge := LibRep.gen ⟨frameEdgePlace L hdiag hr₀ hrh₀ (probeRefNorm_ne_zero L hW₀)⟩

include scale in
/-- **The odd weight of every odd residue, in the chart, is represented** (periodic moments, `lineT_placed`). -/
theorem frame_oddWeight_rep {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)
    {k : ℕ} (hk : par k = true) :
    LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ()))
      (oddIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) * clsState (fun C => liftMoment L C k)) := by
  have hk2 : k % 2 = 1 := by simpa [par] using hk
  have hodd : Odd (k % L.period) := Nat.odd_iff.mpr ((mod_period_mod_two L k).trans hk2)
  have e : clsState (fun C => liftMoment L C k) = frameMomentVec L (k % L.period) := by
    ext C u
    exact (liftMoment_mod_period L C k).symm
  rw [e]
  rcases frameOddWeight_placedOrZero L hdiag hr₀ hodd hrh₀ hW₀ (probeRefNorm_ne_zero L hW₀) with h0 | hP
  · have h0' : oddIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) * frameMomentVec L (k % L.period) = 0 := h0
    rw [h0']
    exact libRep_zero (class_struct_ok L hdiag scale) _
  · exact LibRep.gen hP

include hdiag scale in
/-- **The even weight of every even residue is represented** (periodic moments; the class sizes at residue zero). -/
theorem frame_evenWeight_rep {k : ℕ} (hk : par k = false) :
    LibRep (classLibrary L) (X := .empty) (Y := .letter ()) (clsState (fun C => liftMoment L C k)) := by
  have hk2 : k % 2 = 0 := by
    have : ¬ (k % 2 = 1) := by simpa [par] using hk
    omega
  have hm : k % L.period % 2 = 0 := (mod_period_mod_two L k).trans hk2
  have e : clsState (fun C => liftMoment L C k) = frameMomentVec L (k % L.period) := by
    ext C u
    exact (liftMoment_mod_period L C k).symm
  rw [e]
  by_cases h0 : k % L.period = 0
  · have e0 : frameMomentVec L (k % L.period) = (L.rowSize : ℂ) • unitMatrix (n := L.order) := by
      ext C u
      simp only [frameMomentVec, Matrix.of_apply, h0, SymPlGH.Evaluation.Ordinary.liftMoment_zero,
        Matrix.smul_apply, unitMatrix, smul_eq_mul, mul_one]
    rw [e0]
    exact (unit_rep (class_struct_ok L hdiag scale)).smul _
  · rcases frameEvenWeight_placedOrZero L hdiag (Nat.even_iff.mpr hm) (by omega) with h0' | hP
    · rw [h0']
      exact libRep_zero (class_struct_ok L hdiag scale) _
    · exact LibRep.gen hP

end Frame

/-! ### The palette states of the ordinary line -/

section LinePalette

open SymPlGH.Decision.Diagram SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest
  SymPlGH.Assembly

variable {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ}
  (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb)
  (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y))
  (hdiag : ∀ a, Lf.core a a = 1)

include hdiag in
/-- **Every encoded literal slot of the palette is represented in the class library of the tuple lift** (Section 43:
every primitive state is actual up to scale), in the chart of the reference field of an odd residue
`r₀ < h` with a nonzero moment. -/
theorem frame_palSlotEnc_repAt [NeZero (nCls c)] {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ}
    {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (hdiagr : ∀ a, Lr.core a a = 1)
    (scale : Lr.scale = 1) (dq : Fin Q ≃ (Fin (ordDegAt pf c) → Fin qb))
    (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
    (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0)
    {i : ℕ} (hi : i < npAt pf c) :
    LibRep (classLibrary Lr) (X := .empty) (Y := hostWord (wR (palSS i)))
      (palSlotEncAt pf Lf hL hr hc he Lr dc (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) i) :=
  palSlotEnc_repAt pf Lf hL hr hc he hdiag Lr dq dc hcls hph hcore rfl (framePalReps Lr hdiagr scale hr₀ hrh₀ hW₀)
    (fun _ _ hp => frame_oddWeight_rep Lr hdiagr scale hr₀ hrh₀ hW₀ hp)
    (fun _ _ hp => frame_evenWeight_rep Lr hdiagr scale hp) i hi

/-! ### The palette states and the cup of the line -/

variable [NeZero (nCls c)] {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ} {Mq : Matrix (Fin Q) (Fin Q) Kf}
  (Lr : OrdinaryLift fun x y => ι (Mq x y)) (hdiagr : ∀ a, Lr.core a a = 1) (scale : Lr.scale = 1)
  (dq : Fin Q ≃ (Fin (ordDegAt pf c) → Fin qb)) (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
  (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
  (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
  (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0)
  (e : Fin ((scalarAlphabet Lr.order).dim ()) ≃ Fin (qOfAt pf c))
  (hE : ∀ y, (e (tupleClassEquiv Lf hL hr hc he Lr dc y) : ℕ) = ColNum.num y)

variable (r₀) in
/-- **The palette states of the ordinary line**: the encoded literal slots below `np c`, zero above. -/
def linePalStatesAt (k : ℕ) : Word.Mat (scalarAlphabet Lr.order).dim .empty (hostWord (wR (palSS k))) :=
  if k < npAt pf c then palSlotEncAt pf Lf hL hr hc he Lr dc (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) k else 0

/-- `linePalStatesAt` at the period of the procedure. -/
abbrev linePalStates := @linePalStatesAt codePeriod

variable (r₀) in
/-- **The cup of `A` of the ordinary line**: the palette entry `12` after the right unitor. -/
def linePalCupAt : Word.Mat (scalarAlphabet Lr.order).dim .empty (.tensor (.letter ()) (.letter ())) :=
  (scalarAlphabet Lr.order).read' (.tensor (.id (.letter ())) (.unitR (.letter ()))) *
    (show Word.Mat (scalarAlphabet Lr.order).dim .empty (.tensor (.letter ()) (.tensor (.letter ()) .empty)) from
      palSlotEncAt pf Lf hL hr hc he Lr dc (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) 12)

/-- `linePalCupAt` at the period of the procedure. -/
abbrev linePalCup := @linePalCupAt codePeriod

include hdiag scale hcls hph hcore hr₀ hrh₀ hW₀ in
/-- Every palette state of the line is represented in the class library. -/
theorem linePalStates_libRepAt (k : ℕ) :
    LibRep (classLibrary Lr) (X := .empty) (Y := hostWord (wR (palSS k)))
      (linePalStatesAt pf Lf hL hr hc he Lr hdiagr dc r₀ k) := by
  by_cases hk : k < npAt pf c
  · exact (congrArg (fun M => LibRep (classLibrary Lr) (X := .empty) (Y := hostWord (wR (palSS k))) M)
      (ite_eq_left hk)).mpr (frame_palSlotEnc_repAt pf Lf hL hr hc he hdiag Lr hdiagr scale dq dc hcls hph hcore
        hr₀ hrh₀ hW₀ hk)
  · exact (congrArg (fun M => LibRep (classLibrary Lr) (X := .empty) (Y := hostWord (wR (palSS k))) M)
      (ite_eq_right hk)).mpr (libRep_zero (class_struct_ok Lr hdiagr scale) _)

include hdiag scale hcls hph hcore hr₀ hrh₀ hW₀ in
/-- The palette cup of the line is represented in the class library. -/
theorem linePalCup_libRepAt :
    LibRep (classLibrary Lr) (X := .empty) (Y := .tensor (.letter ()) (.letter ()))
      (linePalCupAt pf Lf hL hr hc he Lr hdiagr dc r₀) :=
  (frame_palSlotEnc_repAt pf Lf hL hr hc he hdiag Lr hdiagr scale dq dc hcls hph hcore hr₀ hrh₀ hW₀
    (by unfold npAt; omega : 12 < npAt pf c)).comp ((LibRep.one (.letter ())).kron (LibRep.unitR (.letter ())))

include hE in
/-- The numbered matrix of a line palette state is the encoded palette value, and zero past the
    palette. -/
theorem matE_linePalStatesAt (k : ℕ) :
    matE (treeNum e (hostWord (wR (palSS k)))) finOneEquiv.symm (linePalStatesAt pf Lf hL hr hc he Lr hdiagr dc r₀ k) =
      if k < npAt pf c then encValAt pf c Lv (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
        (tupleClassEquiv Lf hL hr hc he Lr dc) (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)) k
      else 0 := by
  by_cases hk : k < npAt pf c
  · exact (congrArg (matE _ finOneEquiv.symm) (ite_eq_left hk)).trans
      ((matE_palSlotEncAt pf Lf hL hr hc he Lr dc _ _ e hE k).trans (ite_eq_left hk).symm)
  · exact (congrArg (matE _ finOneEquiv.symm) (ite_eq_right hk)).trans
      ((matE_zero _ _).trans (ite_eq_right hk).symm)

include hE in
/-- The numbered matrix of the line palette cup is palette value twelve. -/
theorem matE_linePalCupAt :
    matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm
      (linePalCupAt pf Lf hL hr hc he Lr hdiagr dc r₀) = palValAt pf c Lv 12 :=
  (matE_unitR_cup e _).trans ((matE_palSlotEncAt pf Lf hL hr hc he Lr dc _ _ e hE 12).trans (encVal_twelveAt pf c Lv _))

include hdiag scale hcls hph hcore hr₀ hrh₀ hW₀ hE in
/-- **The palette states and the cup of the ordinary line** (Section 43): at a tuple lift with a reference
odd residue `r₀ < h` of nonzero moment, the encoded literal slots below `np c` (zero above) and the cup (the entry
`12` after the right unitor) are represented in the class library, and for a numbering of the letter by the flat
numbers of the class tuples their flat matrices are the encoded primitive states of the palette and the entry
`12`. -/
theorem ordLine_paletteAt :
    ∃ (pv : ∀ k, Word.Mat (scalarAlphabet Lr.order).dim .empty (palLeafWordAt pf c k))
      (cup : Word.Mat (scalarAlphabet Lr.order).dim .empty (.tensor (.letter ()) (.letter ()))),
      (∀ k, LibRep (classLibrary Lr) (X := .empty) (Y := palLeafWordAt pf c k) (pv k)) ∧
      LibRep (classLibrary Lr) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup ∧
      (∀ k, matE (treeNum e (palLeafWordAt pf c k)) finOneEquiv.symm (pv k) =
        leafPrimAt pf c Lv (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
          (tupleClassEquiv Lf hL hr hc he Lr dc) (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)) k) ∧
      matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12 :=
  ⟨palLeafStateAt pf _ c (linePalStatesAt pf Lf hL hr hc he Lr hdiagr dc r₀) (linePalCupAt pf Lf hL hr hc he Lr hdiagr dc r₀),
    linePalCupAt pf Lf hL hr hc he Lr hdiagr dc r₀,
    palLeafState_libRepAt pf (linePalStates_libRepAt pf Lf hL hr hc he hdiag Lr hdiagr scale dq dc hcls hph hcore hr₀ hrh₀ hW₀)
      (linePalCup_libRepAt pf Lf hL hr hc he hdiag Lr hdiagr scale dq dc hcls hph hcore hr₀ hrh₀ hW₀),
    linePalCup_libRepAt pf Lf hL hr hc he hdiag Lr hdiagr scale dq dc hcls hph hcore hr₀ hrh₀ hW₀,
    matE_palLeafStateAt pf e (matE_linePalStatesAt pf Lf hL hr hc he Lr hdiagr dc e hE)
      (matE_linePalCupAt pf Lf hL hr hc he Lr hdiagr dc e hE),
    matE_linePalCupAt pf Lf hL hr hc he Lr hdiagr dc e hE⟩

variable (frt : SymPlGH.FiniteType.OrdinaryFRT Mq)

include hdiag hcls hph hcore hW₀ in
/-- **The palette states of the line are generated in the alphabet of the frame** (for Theorem 43.9). -/
theorem linePalStates_memAt (k : ℕ) :
    linePalStatesAt pf Lf hL hr hc he Lr hdiagr dc r₀ k ∈
      (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty (hostWord (wR (palSS k))) := by
  have hmem := palSlotEnc_memAt pf Lf hL hr hc he hdiag Lr dq dc hcls hph hcore rfl (framePalHosts Lr hdiagr frt hW₀)
    (fun k _ hp => frame_oddWeight_mem Lr hdiagr frt r₀ _ hp)
    (fun k _ hp => frame_evenWeight_mem Lr hdiagr frt r₀ _ hp)
  by_cases hk : k < npAt pf c
  · exact (congrArg (· ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty
      (hostWord (wR (palSS k)))) (ite_eq_left hk)).mpr (hmem k hk)
  · exact (congrArg (· ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty
      (hostWord (wR (palSS k)))) (ite_eq_right hk)).mpr (Submodule.zero_mem _)

include hdiag hcls hph hcore hW₀ in
/-- **The cup of `A` of the line is generated in the alphabet of the frame.** -/
theorem linePalCup_memAt :
    linePalCupAt pf Lf hL hr hc he Lr hdiagr dc r₀ ∈
      (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty (.tensor (.letter ()) (.letter ())) :=
  (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).comp_mem
    (palSlotEnc_memAt pf Lf hL hr hc he hdiag Lr dq dc hcls hph hcore rfl (framePalHosts Lr hdiagr frt hW₀)
      (fun k _ hp => frame_oddWeight_mem Lr hdiagr frt r₀ _ hp)
      (fun k _ hp => frame_evenWeight_mem Lr hdiagr frt r₀ _ hp) 12 (show 12 < npAt pf c by unfold npAt; omega))
    ((frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).read_mem (.tensor (.id (.letter ())) (.unitR (.letter ()))))

include hdiag scale hcls hph hcore hr₀ hrh₀ hW₀ hE in
/-- **The palette of the ordinary line, represented and generated in the frame** (for Theorem 43.9): the
palette leaves and the cup of `A` of `ordLine_palette` are represented in the class library and generated in the
alphabet of the frame, with the literal values of the palette leaves and of the palette entry `12`. -/
theorem ordLine_frame_paletteAt :
    ∃ (pv : ∀ k, Word.Mat (scalarAlphabet Lr.order).dim .empty (palLeafWordAt pf c k))
      (cup : Word.Mat (scalarAlphabet Lr.order).dim .empty (.tensor (.letter ()) (.letter ()))),
      (∀ k, LibRep (classLibrary Lr) (X := .empty) (Y := palLeafWordAt pf c k) (pv k)) ∧
      LibRep (classLibrary Lr) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup ∧
      (∀ k, pv k ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty (palLeafWordAt pf c k)) ∧
      cup ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty (.tensor (.letter ()) (.letter ())) ∧
      (∀ k, matE (treeNum e (palLeafWordAt pf c k)) finOneEquiv.symm (pv k) =
        leafPrimAt pf c Lv (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
          (tupleClassEquiv Lf hL hr hc he Lr dc) (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)) k) ∧
      matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12 := by
  have hpvl := matE_linePalStatesAt pf Lf hL hr hc he Lr hdiagr dc (r₀ := r₀) e hE
  have hcupl := matE_linePalCupAt pf Lf hL hr hc he Lr hdiagr dc (r₀ := r₀) e hE
  have heq : ∀ k, palLeafStateAt pf (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)) c
      (linePalStatesAt pf Lf hL hr hc he Lr hdiagr dc r₀) (linePalCupAt pf Lf hL hr hc he Lr hdiagr dc r₀) k =
      palLeafStateAt pf (scalarAlphabet Lr.order) c (linePalStatesAt pf Lf hL hr hc he Lr hdiagr dc r₀)
        (linePalCupAt pf Lf hL hr hc he Lr hdiagr dc r₀) k := fun k =>
    matE_injective (treeNum e (palLeafWordAt pf c k)) finOneEquiv.symm
      ((matE_palLeafStateAt pf (F := frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)) e hpvl hcupl k).trans
        (matE_palLeafStateAt pf (F := scalarAlphabet Lr.order) e hpvl hcupl k).symm)
  refine ⟨palLeafStateAt pf _ c (linePalStatesAt pf Lf hL hr hc he Lr hdiagr dc r₀) (linePalCupAt pf Lf hL hr hc he Lr hdiagr dc r₀),
    linePalCupAt pf Lf hL hr hc he Lr hdiagr dc r₀,
    palLeafState_libRepAt pf (linePalStates_libRepAt pf Lf hL hr hc he hdiag Lr hdiagr scale dq dc hcls hph hcore hr₀ hrh₀ hW₀)
      (linePalCup_libRepAt pf Lf hL hr hc he hdiag Lr hdiagr scale dq dc hcls hph hcore hr₀ hrh₀ hW₀),
    linePalCup_libRepAt pf Lf hL hr hc he hdiag Lr hdiagr scale dq dc hcls hph hcore hr₀ hrh₀ hW₀, fun k => ?_,
    linePalCup_memAt pf Lf hL hr hc he hdiag Lr hdiagr dq dc hcls hph hcore hW₀ frt,
    matE_palLeafStateAt pf e hpvl hcupl, hcupl⟩
  rw [← heq k]
  exact palLeafState_memAt pf (linePalStates_memAt pf Lf hL hr hc he hdiag Lr hdiagr dq dc hcls hph hcore hW₀ frt)
    (linePalCup_memAt pf Lf hL hr hc he hdiag Lr hdiagr dq dc hcls hph hcore hW₀ frt) k

/-- `ordLine_frame_paletteAt` at the period of the procedure. -/
theorem ordLine_frame_palette {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ} (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb) (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y)) (hdiag : ∀ a, Lf.core a a = 1) [NeZero (nCls c)] {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ} {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (hdiagr : ∀ a, Lr.core a a = 1) (scale : Lr.scale = 1) (dq : Fin Q ≃ (Fin (ordDeg c) → Fin qb)) (dc : Fin Lr.order ≃ (Fin (ordDeg c) → Fin Lf.order)) (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t)) (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExp c t) (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExp c t) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0) (e : Fin ((scalarAlphabet Lr.order).dim ()) ≃ Fin (qOf c)) (hE : ∀ y, (e (tupleClassEquiv Lf hL hr hc he Lr dc y) : ℕ) = ColNum.num y) (frt : SymPlGH.FiniteType.OrdinaryFRT Mq) :
    ∃ (pv : ∀ k, Word.Mat (scalarAlphabet Lr.order).dim .empty (palLeafWord c k))
      (cup : Word.Mat (scalarAlphabet Lr.order).dim .empty (.tensor (.letter ()) (.letter ()))),
      (∀ k, LibRep (classLibrary Lr) (X := .empty) (Y := palLeafWord c k) (pv k)) ∧
      LibRep (classLibrary Lr) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup ∧
      (∀ k, pv k ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty (palLeafWord c k)) ∧
      cup ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty (.tensor (.letter ()) (.letter ())) ∧
      (∀ k, matE (treeNum e (palLeafWord c k)) finOneEquiv.symm (pv k) =
        leafPrim c Lv (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
          (tupleClassEquiv Lf hL hr hc he Lr dc) (repGauge Lf hr fun t : Fin (ordDeg c) => ordExp c t)) k) ∧
      matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palVal c Lv 12 :=
  ordLine_frame_paletteAt codePeriod (qb := qb) (D := D) (Lf := Lf) (c := c) (Lv := Lv) (hL := hL) (hr := hr) (hc := hc) (he := he) (hdiag := hdiag) (Q := Q) (Kf := Kf) (ι := ι) (Mq := Mq) (Lr := Lr) (hdiagr := hdiagr) (scale := scale) (dq := dq) (dc := dc) (hcls := hcls) (hph := hph) (hcore := hcore) (r₀ := r₀) (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀) (e := e) (hE := hE) (frt := frt)

end LinePalette

end SymPlGH.Decision.Compile.Bal.OrdPal
