module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsC
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProduct

/-!
# The bit law of the edge

Lemma 17.16 (the crossing of the strand and the odd letter).

On a word of one letter the exchange `pass x : x ⊗ N → N ⊗ x` of the strand past the letter acts through the unitors
(`passT`, `passTW`), and a map of words of one letter is a map of the letter (`letterMap`), its operators at the
letter being those of the letter map (`shapeAt_letterMap`). At the cut the edge is such a map of its odd letter
(`edgeLetter`); its fibre identities carry the left multiplication by the generator twisted by `φ o false` to the
right multiplication by the generator, and the right multiplication by the generator twisted by `φ o true` to the left
one (`twistR`), which is the bit law of the edge (`bit_edge`). The exchange the other way, `passR x : N ⊗ x → x ⊗ N`,
carries the generator to an element of the strand at the right label of the letter (`PassesUR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {n : ℕ} (σ : Fin n → L)

/-- The left unitor as a generated map. -/
def unitLM (X : Word L) : F.homSpan (.tensor .empty X) X :=
  ⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩

/-- **The exchange of the strand from the right of a word of one letter to its left**, through the unitors. -/
def passT {N X : Word L} (pass : F.homSpan (.tensor X N) (.tensor N X)) :
    F.homSpan (.tensor (.tensor X .empty) N) (.tensor N (.tensor X .empty)) :=
  ⟨((1 : Mat F.dim N N) ⊗ₖ (unitRInv X).1) * (pass.1 * (((1 : Mat F.dim X X) ⊗ₖ (unitLM N).1) *
      ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim .empty) (Index F.dim N)))),
    F.comp_mem (F.comp_mem (F.comp_mem (F.read_mem (.assoc X .empty N)) (F.tensor_mem (F.one_mem X) (unitLM N).2))
      pass.2) (F.tensor_mem (F.one_mem N) (unitRInv X).2)⟩

/-- The passage of a word past the generator, applied to a tensor of vectors. -/
theorem passT_mulVec {N X : Word L} (pass : F.homSpan (.tensor X N) (.tensor N X)) {a c : Lab}
    (t : R.Idx X a c → ℂ) (e : R.Idx N c c → ℂ) (e' : R.Idx N a a → ℂ) (t' : R.Idx X a c → ℂ)
    (hp : R.map pass a c *ᵥ (R.J X N a c *ᵥ relTensorVec c t e) = R.J N X a c *ᵥ relTensorVec a e' t') :
    R.map (passT pass) a c *ᵥ (R.J (.tensor X .empty) N a c *ᵥ
        relTensorVec c (R.J X .empty a c *ᵥ relTensorVec c t (Pi.single (R.unitPt c) 1)) e) =
      R.J N (.tensor X .empty) a c *ᵥ
        relTensorVec a e' (R.J X .empty a c *ᵥ relTensorVec c t' (Pi.single (R.unitPt c) 1)) := by
  have hA : (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim .empty) (Index F.dim N)) :
      Mat F.dim (.tensor (.tensor X .empty) N) (.tensor X (.tensor .empty N))) ∈
        F.homSpan (.tensor (.tensor X .empty) N) (.tensor X (.tensor .empty N)) :=
    F.read_mem (.assoc X .empty N)
  have hL : ((1 : Mat F.dim X X) ⊗ₖ (unitLM N).1 : Mat F.dim (.tensor X (.tensor .empty N)) (.tensor X N)) ∈
      F.homSpan (.tensor X (.tensor .empty N)) (.tensor X N) := F.tensor_mem (F.one_mem X) (unitLM N).2
  have hI : ((1 : Mat F.dim N N) ⊗ₖ (unitRInv X).1 : Mat F.dim (.tensor N X) (.tensor N (.tensor X .empty))) ∈
      F.homSpan (.tensor N X) (.tensor N (.tensor X .empty)) := F.tensor_mem (F.one_mem N) (unitRInv X).2
  rw [show R.map (passT pass) a c = _ from R.map_comp ⟨_, F.comp_mem (F.comp_mem hA hL) pass.2⟩ ⟨_, hI⟩ a c,
    R.map_comp ⟨_, F.comp_mem hA hL⟩ pass a c, R.map_comp ⟨_, hA⟩ ⟨_, hL⟩ a c]
  simp only [← mulVec_mulVec]
  erw [R.J_assoc X .empty N a c c c t (Pi.single (R.unitPt c) 1) e]
  have h1 := R.j_natural ⟨1, F.one_mem X⟩ (unitLM N) a c c t
    (R.J .empty N c c *ᵥ relTensorVec c (Pi.single (R.unitPt c) 1) e)
  rw [R.map_one, one_mulVec] at h1
  erw [h1, R.J_unitL N c c e, hp]
  have h2 := R.j_natural ⟨1, F.one_mem N⟩ (unitRInv X) a c a e' t'
  rw [R.map_one, one_mulVec, R.unitRInv_mulVec] at h2
  exact h2

/-- **The exchange of the strand from the right of a word of one letter to its left**; zero on other words. -/
def passTW {N : Word L} (pass : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.tensor N (.letter (σ x)))) :
    ∀ U : List (Fin n), F.homSpan (.tensor (ofList σ U) N) (.tensor N (ofList σ U))
  | [x] => passT (pass x)
  | _ => 0

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)

/-- An operator at the only position of a word of one letter, through the inverse right unitor. -/
theorem shapeAt_single_unitRInv
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (x : Fin n) (a c : Lab) :
    shapeAt Pp.fibre σ H [x] 0 a c * R.map (unitRInv (.letter (σ x))) a c =
      R.map (unitRInv (.letter (σ x))) a c * H x a c := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, R.unitRInv_mulVec, R.unitRInv_mulVec]
  exact RegularFermionFibre.shapeAt_cons_zero_mulVec Pp.fibre σ H x [] a c c _ _

/-- **A map between words of one letter as a map of the letter**, between the right unitors. -/
def letterMap (w₁ w₂ : List (Fin n)) (x : Fin n) (h₁ : w₁ = [x]) (h₂ : w₂ = [x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) : F.homSpan (.letter (σ x)) (.letter (σ x)) := by
  subst h₁ h₂
  exact ⟨(oneRead σ x).1 * (c.1 * (unitRInv (.letter (σ x))).1),
    F.comp_mem (F.comp_mem (unitRInv _).2 c.2) (oneRead σ x).2⟩

/-- **An intertwining by a map of the letter is an intertwining by the map of words of one letter.** -/
theorem shapeAt_letterMap (w₁ w₂ : List (Fin n)) (x : Fin n) (h₁ : w₁ = [x]) (h₂ : w₂ = [x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (H H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (a b : Lab)
    (h : H x a b * R.map (letterMap σ w₁ w₂ x h₁ h₂ c) a b = R.map (letterMap σ w₁ w₂ x h₁ h₂ c) a b * H' x a b) :
    shapeAt Pp.fibre σ H w₂ 0 a b * R.map c a b = R.map c a b * shapeAt Pp.fibre σ H' w₁ 0 a b := by
  subst h₁ h₂
  have hio : (unitRInv (F := F) (.letter (σ x))).1 * (oneRead (F := F) σ x).1 = 1 :=
    SymPlGH.Evaluation.Symmetric.ofEquiv_adj_mul_self _
  have hoi : (oneRead (F := F) σ x).1 * (unitRInv (F := F) (.letter (σ x))).1 = 1 :=
    SymPlGH.Evaluation.Symmetric.ofEquiv_mul_adj_self _
  have mio : R.map (unitRInv (.letter (σ x))) a b * R.map (oneRead σ x) a b = 1 := by
    rw [← R.map_comp]; exact (congrArg (fun g => R.map g a b) (Subtype.ext hio)).trans (R.map_one _ a b)
  have moi : R.map (oneRead σ x) a b * R.map (unitRInv (.letter (σ x))) a b = 1 := by
    rw [← R.map_comp]; exact (congrArg (fun g => R.map g a b) (Subtype.ext hoi)).trans (R.map_one _ a b)
  have e1 : R.map (letterMap σ [x] [x] x rfl rfl c) a b =
      R.map (oneRead σ x) a b * (R.map c a b * R.map (unitRInv (.letter (σ x))) a b) := by
    have k1 := R.map_comp (unitRInv (F := F) (.letter (σ x))) c a b
    have k2 := R.map_comp (⟨c.1 * (unitRInv (F := F) (.letter (σ x))).1, F.comp_mem (unitRInv _).2 c.2⟩ :
      F.homSpan (.letter (σ x)) (ofList σ [x])) (oneRead σ x) a b
    rw [← k1, ← k2]
    rfl
  have hc : R.map c a b = R.map (unitRInv (.letter (σ x))) a b * R.map (letterMap σ [x] [x] x rfl rfl c) a b *
      R.map (oneRead σ x) a b := by
    rw [e1]
    simp only [← Matrix.mul_assoc, mio, Matrix.one_mul]
    rw [Matrix.mul_assoc, mio, Matrix.mul_one]
  have hs := shapeAt_single_unitRInv R σ Pp H x a b
  have hs' := shapeAt_single_unitRInv R σ Pp H' x a b
  have hs'' : H' x a b * R.map (oneRead σ x) a b = R.map (oneRead σ x) a b * shapeAt Pp.fibre σ H' [x] 0 a b := by
    calc H' x a b * R.map (oneRead σ x) a b
        = R.map (oneRead σ x) a b * (R.map (unitRInv (.letter (σ x))) a b * H' x a b) * R.map (oneRead σ x) a b := by
          rw [← Matrix.mul_assoc, moi, Matrix.one_mul]
      _ = _ := by rw [← hs', Matrix.mul_assoc, Matrix.mul_assoc, mio, Matrix.mul_one]
  rw [hc]
  simp only [← Matrix.mul_assoc]
  rw [hs, Matrix.mul_assoc _ (H x a b), h, Matrix.mul_assoc, Matrix.mul_assoc, hs'']
  simp only [Matrix.mul_assoc]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  (carrier : PLetter Lf.period → Prop) [DecidablePred carrier]
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))
  (u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)

/-- The input word of the edge is the odd letter. -/
theorem cutSigIn_edge {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool) :
    cutSigIn T R (.edge o) = [(physRoles T R).letter (.odd o)] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the edge is the odd letter. -/
theorem cutSigOut_edge {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool) :
    cutSigOut T R (.edge o) = [(physRoles T R).letter (.odd o)] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

variable (passR : ∀ y : PLetter Lf.period,
    (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.tensor (.letter y) (.letter qStrandL)))

/-- **The generator twisted on the right by a family of elements of the strand** `u b ⋆ s b`. -/
abbrev twistR (s : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ) : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ :=
  fun b => Rg.rightMul (actR qStrandL) (s b) b (u b)

/-- The edge of an odd letter as a map of the letter. -/
abbrev edgeLetter {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o)))) :
    (cutPalB pd).homSpan (.letter (cutL (.odd o))) (.letter (cutL (.odd o))) :=
  RegularFibre.letterMap (someL (physLetterT T R)) _ _ _ (cutSigIn_edge T R o) (cutSigOut_edge T R o)
    (cutCoupon T R (.edge o) h)

variable {T carrier actL actR u}

/-- **The bit law of the edge** ( at the odd generator, Lemma 17.20): from the fibre identities of the edge
on its letter, `L_{φ ⋆ u a} E = E R_{u c} Γ` and `R_{u c ⋆ φ'} E = E L_{u a} Γ` with the grading `Γ` of the input. -/
theorem bit_edge (φ : Bool → Bool → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)
    (Γ : ∀ (y : PLetter Lf.period) (a b : J₀), Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
    (hcX : ∀ o, carrier (cutL (.odd o)))
    (hΨ : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : J₀),
      Rg.leftMulMat (actL (cutL (.odd o))) (twistL actL u (φ o false) a) c * Rg.map (edgeLetter T R o h) a c =
        Rg.map (edgeLetter T R o h) a c * (Rg.rightMulMat (actR (cutL (.odd o))) (u c) a * Γ (cutL (.odd o)) a c))
    (hΦ : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : J₀),
      Rg.rightMulMat (actR (cutL (.odd o))) (twistR actR u (φ o true) c) a * Rg.map (edgeLetter T R o h) a c =
        Rg.map (edgeLetter T R o h) a c * (Rg.leftMulMat (actL (cutL (.odd o))) (u a) c * Γ (cutL (.odd o)) a c)) :
    BitLawEdge T Pp (oddGenL carrier actL u) (oddGenR carrier actR u)
      (fun o => oddGenL carrier actL (twistL actL u (φ o false)))
      (fun o => oddGenR carrier actR (twistR actR u (φ o true))) (fun y _ _ _ a b => Γ y a b) := by
  intro extra R o h a c
  refine ⟨RegularFibre.shapeAt_letterMap Rg (someL (physLetterT T R)) Pp _ _ _ (cutSigIn_edge T R o)
      (cutSigOut_edge T R o) (cutCoupon T R (.edge o) h) _ _ a c ?_,
    RegularFibre.shapeAt_letterMap Rg (someL (physLetterT T R)) Pp _ _ _ (cutSigIn_edge T R o)
      (cutSigOut_edge T R o) (cutCoupon T R (.edge o) h) _ _ a c ?_⟩
  · have hc : carrier (someL (physLetterT T R) ((physRoles T R).letter (.odd o))) := hcX o
    simp only [oddGenL, oddGenR, hc, ↓reduceIte]
    exact hΨ R o h a c
  · have hc : carrier (someL (physLetterT T R) ((physRoles T R).letter (.odd o))) := hcX o
    simp only [oddGenL, oddGenR, hc, ↓reduceIte]
    exact hΦ R o h a c

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
