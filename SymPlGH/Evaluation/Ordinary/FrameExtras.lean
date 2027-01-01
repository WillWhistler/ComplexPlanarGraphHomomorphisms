module

public import SymPlGH.Evaluation.Ordinary.ClassOddExtras
public import SymPlGH.Evaluation.Ordinary.OddStrand
public import SymPlGH.Evaluation.Symmetric.Extension

/-!
# The palette states and odd products of an ordinary sheet as extras of the frame ambient

Section 43 (the tested palette: balanced products, unit on `A`, edge state `vec S`, weights
`W'(n, j)` of parity `n`, adjoints, the coordinate cups and caps of both sorts; `X` is encoded by a nonzero odd
weight `f` through `J_f x = T* vec(x f*) / ‖f‖`; the concrete category over the pointed regular frame) and
Lemmas 17.2 and 17.7.

The decision of the ordinary branch reads its palette on the code alphabet of the lift, with the odd
sort presented on the even pair by the chart `j = oddIso D φ` of a reference odd residue `r₀`
(`φ = liftPhi L r₀ c₀`). Besides the odd extras of the first opening (`OddExtra`), the palette needs
the even field states `w_r = Σ_C W_C(r) e_C` of the even residues, the odd weights in the chart
`j (Σ_C W_C(r) e_C)` of the odd residues, the class product of two odd letters read through the
chart, `Z = μ (j* ⊗ j*)`, and the edge state `(j ⊗ j) vec S` (`FrameExtra`, `frameExtraMat`). Each
is a diagram of the parity calculus at an all-even boundary, hence a class table of a plane gadget
Lemma 17.2. The code passes these maps only up to their charges (Lemmas 17.7 and 17.8),
so they are extras of the ambient of the frame category without a passing condition: the frame
category takes, among the maps of this ambient, those natural for the passage of the frame.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open Matrix
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The extras of the frame ambient of an ordinary sheet**: the odd extras of the first opening,
the even field states of the even residues `2 ≤ r < h`, the odd weights of the odd residues `r < h`
in the chart of the reference residue, the class product of two odd letters in the chart, and the
edge state in the chart. -/
inductive FrameExtra : Word Unit → Word Unit → Type
  | odd {X Y : Word Unit} (g : OddExtra L X Y) : FrameExtra X Y
  | evenWeight (r : ℕ) (hr : Even r) (h2 : 2 ≤ r) (hrh : r < L.period) : FrameExtra .empty (.letter ())
  | oddWeight (r : ℕ) (hr : Odd r) (hrh : r < L.period) : FrameExtra .empty pair
  | selfPair : FrameExtra (.tensor pair pair) (.letter ())
  | edge : FrameExtra .empty (.tensor pair pair)

/-- The chart `j e_C = e_C ⊗ S̄(C, ·) φ` of the odd sort on the even pair, for the reference residue
`r₀` and normalisation `c₀`. -/
abbrev frameOddChart (hdiag : ∀ a, L.core a a = 1) (r₀ : ℕ) (c₀ : ℂ) :
    Matrix (Fin L.order × Fin L.order) (Fin L.order) ℂ :=
  oddIso (triangleDataOfLift L hdiag) (liftPhi L r₀ c₀)

/-- The class vector of the moments of residue `r`, `Σ_C W_C(r) e_C`. -/
def frameMomentVec (r : ℕ) : Matrix (Fin L.order) Unit ℂ := Matrix.of fun C _ => liftMoment L C r

/-- The class edge state `vec S = Σ_{a,b} S(a, b) e_a ⊗ e_b`. -/
def frameEdgeVec (hdiag : ∀ a, L.core a a = 1) : Matrix (Fin L.order × Fin L.order) Unit ℂ :=
  Matrix.of fun p _ => (triangleDataOfLift L hdiag).H p.1 p.2

/-- **The matrices of the extras of the frame ambient**, for the reference odd residue `r₀` and
normalisation `c₀`. -/
def frameExtraMat (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ) :
    {X Y : Word Unit} → FrameExtra L X Y → Mat (liftAlph L hdiag frt).dim X Y
  | _, _, .odd g => oddExtraMat L hdiag frt r₀ c₀ g
  | _, _, .evenWeight r _ _ _ => frameMomentVec L r
  | _, _, .oddWeight r _ _ => frameOddChart L hdiag r₀ c₀ * frameMomentVec L r
  | _, _, .selfPair => (classCopy (n := L.order))ᴴ *
      ((frameOddChart L hdiag r₀ c₀)ᴴ ⊗ₖ (frameOddChart L hdiag r₀ c₀)ᴴ)
  | _, _, .edge => (frameOddChart L hdiag r₀ c₀ ⊗ₖ frameOddChart L hdiag r₀ c₀) * frameEdgeVec L hdiag

/-- **The alphabet of the frame ambient of an ordinary sheet**: the code alphabet of the lift with
the extras of the frame. -/
abbrev frameAlph (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ) :
    Alphabet Unit :=
  SymPlGH.Evaluation.Symmetric.extendAlphabet (liftAlph L hdiag frt) (FrameExtra L)
    (frameExtraMat L hdiag frt r₀ c₀)

/-- Each frame extra of an ordinary sheet lies in the extended span. -/
theorem frameExtra_mem (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ)
    {X Y : Word Unit} (g : FrameExtra L X Y) :
    frameExtraMat L hdiag frt r₀ c₀ g ∈ (frameAlph L hdiag frt r₀ c₀).homSpan X Y :=
  SymPlGH.Evaluation.Symmetric.extra_mem g

/-- The even field state of an even residue is generated in the frame ambient. -/
theorem frameEvenWeight_mem (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ)
    {r : ℕ} (hr : Even r) (h2 : 2 ≤ r) (hrh : r < L.period) :
    frameMomentVec L r ∈ (frameAlph L hdiag frt r₀ c₀).homSpan .empty (.letter ()) :=
  frameExtra_mem L hdiag frt r₀ c₀ (.evenWeight r hr h2 hrh)

/-- The odd weight of an odd residue, in the chart, is generated in the frame ambient. -/
theorem frameOddWeight_mem (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ)
    {r : ℕ} (hr : Odd r) (hrh : r < L.period) :
    frameOddChart L hdiag r₀ c₀ * frameMomentVec L r ∈ (frameAlph L hdiag frt r₀ c₀).homSpan .empty pair :=
  frameExtra_mem L hdiag frt r₀ c₀ (.oddWeight r hr hrh)

/-- The class product of two odd letters, read through the chart, is generated in the frame
ambient. -/
theorem frameSelfPair_mem (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ) :
    (classCopy (n := L.order))ᴴ * ((frameOddChart L hdiag r₀ c₀)ᴴ ⊗ₖ (frameOddChart L hdiag r₀ c₀)ᴴ) ∈
      (frameAlph L hdiag frt r₀ c₀).homSpan (.tensor pair pair) (.letter ()) :=
  frameExtra_mem L hdiag frt r₀ c₀ .selfPair

/-- The edge state in the chart is generated in the frame ambient. -/
theorem frameEdgeState_mem (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ) :
    (frameOddChart L hdiag r₀ c₀ ⊗ₖ frameOddChart L hdiag r₀ c₀) * frameEdgeVec L hdiag ∈
      (frameAlph L hdiag frt r₀ c₀).homSpan .empty (.tensor pair pair) :=
  frameExtra_mem L hdiag frt r₀ c₀ .edge

/-- The odd extras of the first opening are generated in the frame ambient. -/
theorem frameOddExtra_mem (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ)
    {X Y : Word Unit} (g : OddExtra L X Y) :
    oddExtraMat L hdiag frt r₀ c₀ g ∈ (frameAlph L hdiag frt r₀ c₀).homSpan X Y :=
  frameExtra_mem L hdiag frt r₀ c₀ (.odd g)

/-- The generated maps of the code alphabet are generated in the frame ambient. -/
theorem liftAlph_le_frame (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ)
    (X Y : Word Unit) :
    (liftAlph L hdiag frt).homSpan X Y ≤ (frameAlph L hdiag frt r₀ c₀).homSpan X Y :=
  SymPlGH.Evaluation.Symmetric.homSpan_le_extend X Y

end SymPlGH.Evaluation.Ordinary
