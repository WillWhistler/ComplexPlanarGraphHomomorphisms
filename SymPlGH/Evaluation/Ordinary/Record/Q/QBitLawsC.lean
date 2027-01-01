module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsB
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineFields

/-!
# The bit laws of the roles passing a line on the left

Lemma 17.8 (the exchange of the strand past a field line, natural, with
`μ (l ⊗ I) = μ (I ⊗ l) s`, the module law of the line multiplication).

The exchange `pass x : x ⊗ N → N ⊗ x` of the strand past a letter at the head of a word acts on the word with the
strand inserted after its head letter through the associators (`passHeadW`). When it carries the generator at the right
label of the letter to an element `uv` of the strand at its left label (`hpass`), a map from the word whose left
multiplication of the second letter is the left multiplication of its output after the exchange (`hg`) carries the
left generator at the second letter to the left multiplication by `uv` at the head of its output (`pass_head_comm`).
At the cut the exchange past a line carries the generator to its twist `s ℓ ⋆ u` (`PassesU`, `twistL`), and this is
the left conjunct of the bit laws of the even and the odd field and of the exchange (`bit_evenField`,
`bit_oddField`, `bit_exch_left`), the right conjuncts of the fields being maps of right modules.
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

/-- **The exchange of the strand past the head letter of a word**, through the associators. -/
def passHead {N X : Word L} (pass : F.homSpan (.tensor X N) (.tensor N X)) (W : Word L) :
    F.homSpan (.tensor X (.tensor N W)) (.tensor N (.tensor X W)) :=
  ⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim W)) *
      ((pass.1 ⊗ₖ (1 : Mat F.dim W W)) * (assocInv X N W).1),
    F.comp_mem (F.comp_mem (assocInv X N W).2 (F.tensor_mem pass.2 (F.one_mem W))) (F.read_mem (.assoc N X W))⟩

/-- **The exchange of the strand past the head letter of a word**; zero on the empty word. -/
def passHeadW {N : Word L} (pass : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.tensor N (.letter (σ x)))) :
    ∀ U : List (Fin n), F.homSpan (insWord σ N U) (.tensor N (ofList σ U))
  | [] => 0
  | x :: W => passHead (pass x) (ofList σ W)

/-- The passage at the head of a word applied to a vector. -/
theorem passHead_mulVec {N X : Word L} (pass : F.homSpan (.tensor X N) (.tensor N X)) (W : Word L) {a m c : Lab}
    (t : R.Idx X a m → ℂ) (e : R.Idx N m m → ℂ) (y : R.Idx W m c → ℂ) (e' : R.Idx N a a → ℂ) (t' : R.Idx X a m → ℂ)
    (hp : R.map pass a m *ᵥ (R.J X N a m *ᵥ relTensorVec m t e) = R.J N X a m *ᵥ relTensorVec a e' t') :
    R.map (passHead pass W) a c *ᵥ (R.J X (.tensor N W) a c *ᵥ relTensorVec m t (R.J N W m c *ᵥ relTensorVec m e y)) =
      R.J N (.tensor X W) a c *ᵥ relTensorVec a e' (R.J X W a c *ᵥ relTensorVec m t' y) := by
  have h1 := R.map_comp (assocInv X N W)
    (⟨pass.1 ⊗ₖ (1 : Mat F.dim W W), F.tensor_mem pass.2 (F.one_mem W)⟩ :
      F.homSpan (.tensor (.tensor X N) W) (.tensor (.tensor N X) W)) a c
  have h2 := R.map_comp
    (⟨(pass.1 ⊗ₖ (1 : Mat F.dim W W)) * (assocInv X N W).1,
      F.comp_mem (assocInv X N W).2 (F.tensor_mem pass.2 (F.one_mem W))⟩ :
      F.homSpan (.tensor X (.tensor N W)) (.tensor (.tensor N X) W))
    (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X) (Index F.dim W)), F.read_mem (.assoc N X W)⟩ :
      F.homSpan (.tensor (.tensor N X) W) (.tensor N (.tensor X W))) a c
  rw [passHead, h2, h1, ← mulVec_mulVec, ← mulVec_mulVec, R.assocInv_mulVec X N W a m m c t e y]
  have hn := R.j_natural pass ⟨1, F.one_mem W⟩ a c m (R.J X N a m *ᵥ relTensorVec m t e) y
  rw [R.map_one, one_mulVec, hp] at hn
  rw [hn, R.J_assoc N X W a a m c e' t' y]

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)
  (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)

/-- **A map carrying the left multiplication of the second letter of its word, after the exchange past the head
letter, to the left multiplication of its output** carries the left generator at the second letter to the left
multiplication of its output by the generator carried past the head letter. -/
theorem pass_head_comm {N : Word L} (act : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x)))
    (pass : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.tensor N (.letter (σ x))))
    (u uv : ∀ a, R.Idx N a a → ℂ)
    (H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    {U W : List (Fin n)} (g : F.homSpan (ofList σ U) (ofList σ W))
    (hg : g.1 * (balL σ act U).1 = (headActW σ act W).1 * (((1 : Mat F.dim N N) ⊗ₖ g.1) * (passHeadW σ pass U).1))
    (x y z : Fin n) (U' W' : List (Fin n)) (hU : U = x :: y :: U') (hW : W = z :: W')
    (hpass : ∀ a m (t : R.Idx (.letter (σ x)) a m → ℂ),
      R.map (pass x) a m *ᵥ (R.J (.letter (σ x)) N a m *ᵥ relTensorVec m t (u m)) =
        R.J N (.letter (σ x)) a m *ᵥ relTensorVec a (uv a) t)
    (hy : ∀ a b, H y a b = R.leftMulMat (act y) (u a) b) (hz : ∀ a b, H' z a b = R.leftMulMat (act z) (uv a) b)
    (a c : Lab) :
    shapeAt Pp.fibre σ H' W 0 a c * R.map g a c = R.map g a c * shapeAt Pp.fibre σ H U 1 a c := by
  subst hU hW
  refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b t v => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have e1 := RegularFermionFibre.shapeAt_cons_succ_mulVec Pp.fibre σ H x (y :: U') 0 a c b t v
  rw [e1, R.shapeAt_head Pp σ H y U' (act y) u hy b c, R.shapeAt_head Pp σ H' z W' (act z) uv hz a c,
    R.leftMulMat_mulVec, R.leftMulMat_mulVec]
  erw [← R.balL_mulVec σ act x y U' t (u b) v]
  set G1 : F.homSpan (.tensor N (ofList σ (x :: y :: U'))) (.tensor N (ofList σ (z :: W'))) :=
    ⟨(1 : Mat F.dim N N) ⊗ₖ g.1, F.tensor_mem (F.one_mem N) g.2⟩ with hG1
  have k1 := R.map_comp (passHeadW σ pass (x :: y :: U')) G1 a c
  have k2 := R.map_comp (⟨G1.1 * (passHeadW σ pass (x :: y :: U')).1, F.comp_mem (passHeadW σ pass _).2 G1.2⟩ :
    F.homSpan (insWord σ N (x :: y :: U')) (.tensor N (ofList σ (z :: W')))) (headActW σ act (z :: W')) a c
  have k3 := R.map_comp (balL σ act (x :: y :: U')) g a c
  have hm : R.map g a c * R.map (balL σ act (x :: y :: U')) a c =
      R.map (headActW σ act (z :: W')) a c * (R.map G1 a c * R.map (passHeadW σ pass (x :: y :: U')) a c) := by
    rw [← k3, ← k1, ← k2]
    congr 1
    exact Subtype.ext hg
  have hm' : ∀ z0 : R.Idx (insWord σ N (x :: y :: U')) a c → ℂ,
      R.map g a c *ᵥ (R.map (balL σ act (x :: y :: U')) a c *ᵥ z0) =
        R.map (headActW σ act (z :: W')) a c *ᵥ
          (R.map G1 a c *ᵥ (R.map (passHeadW σ pass (x :: y :: U')) a c *ᵥ z0)) := by
    intro z0
    rw [mulVec_mulVec, hm, ← mulVec_mulVec, ← mulVec_mulVec]
  have hm'' := hm' (R.J (.letter (σ x)) (.tensor N (ofList σ (y :: U'))) a c *ᵥ
    relTensorVec b t (R.J N (ofList σ (y :: U')) b c *ᵥ relTensorVec b (u b) v))
  rw [hm'']
  erw [R.passHead_mulVec (pass x) (ofList σ (y :: U')) t (u b) v (uv a) t (hpass a b t)]
  have hn := R.j_natural ⟨1, F.one_mem N⟩ g a c a (uv a) (R.J (.letter (σ x)) (ofList σ (y :: U')) a c *ᵥ
    relTensorVec b t v)
  rw [R.map_one, one_mulVec] at hn
  rw [hn]
  rfl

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

section Words

variable {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The input word of the even field is the line and `A`. -/
alias cutSigIn_evenField := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.lineSigIn_evenField

/-- The output word of the even field is `A`. -/
theorem cutSigOut_evenField (r : Fin Lf.period) :
    cutSigOut T R (.evenField r) = [(physRoles T R).letter .even] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

/-- The input word of the odd field is the line and `A`. -/
alias cutSigIn_oddField := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.lineSigIn_oddField

/-- The output word of the odd field is the odd letter. -/
theorem cutSigOut_oddField (r : Fin Lf.period) (o : Bool) :
    cutSigOut T R (.oddField r o) = [(physRoles T R).letter (.odd o)] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

/-- The input word of the exchange is the line and the odd letter. -/
alias cutSigIn_exch := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.lineSigIn_exch

/-- The output word of the exchange is the odd letter and the line. -/
theorem cutSigOut_exch (ℓ : LineLetter Lf.period) (o : Bool) :
    cutSigOut T R (.exch ℓ o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.line ℓ.1 ℓ.2)] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

end Words

variable (pass : ∀ y : PLetter Lf.period,
  (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.tensor (.letter qStrandL) (.letter y)))

/-- **The coupon map of a role carries the left multiplication of the second letter of its input, after the exchange
of the strand past the first letter, to the left multiplication of the head of its output.** -/
def QPassHead {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) : Prop :=
  (cutCoupon T R k h).1 * (RegularFibre.balL (someL (physLetterT T R))
      (fun x => actL (someL (physLetterT T R) x)) (cutSigIn T R k)).1 =
    (RegularFibre.headActW (someL (physLetterT T R)) (fun x => actL (someL (physLetterT T R) x))
      (cutSigOut T R k)).1 *
      (((1 : Mat (cutPalB pd).dim (.letter qStrandL) (.letter qStrandL)) ⊗ₖ (cutCoupon T R k h).1 :
          Mat (cutPalB pd).dim (.tensor (.letter qStrandL) (ofList (someL (physLetterT T R)) (cutSigIn T R k)))
            (.tensor (.letter qStrandL) (ofList (someL (physLetterT T R)) (cutSigOut T R k)))) *
        (RegularFibre.passHeadW (someL (physLetterT T R)) (fun x => pass (someL (physLetterT T R) x))
          (cutSigIn T R k)).1)

/-- **The exchange past a letter carries the generator at its right label to the vector `v` at its left label**
(Section 17: the transported generator is the target one times an even central involution). -/
def PassesU (v : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ) (y : PLetter Lf.period) : Prop :=
  ∀ a m (t : Rg.Idx (.letter y) a m → ℂ),
    Rg.map (pass y) a m *ᵥ (Rg.J (.letter y) (.letter qStrandL) a m *ᵥ relTensorVec m t (u m)) =
      Rg.J (.letter qStrandL) (.letter y) a m *ᵥ relTensorVec a (v a) t

/-- **The generator twisted on the left by a family of elements of the strand** `s a ⋆ u a`. -/
abbrev twistL (s : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ) : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ :=
  fun a => Rg.leftMul (actL qStrandL) (s a) a (u a)

variable {T carrier actL actR u pass}

section Laws

variable (s : LineLetter Lf.period → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)
  (hcA : carrier (cutL .even)) (hcX : ∀ o, carrier (cutL (.odd o)))
  (hpU : ∀ ℓ : LineLetter Lf.period, PassesU u pass (twistL actL u (s ℓ)) (cutL (.line ℓ.1 ℓ.2)))
include hcA hcX hpU

/-- **The bit law of the even field** (rule 2 at the odd generator). -/
theorem bit_evenField
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) r h,
      QPassHead T actL pass R (.evenField r) h)
    (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) r h, QTailNat T actR R (.evenField r) h) :
    BitLawEvenField T Pp (oddGenL carrier actL u) (oddGenR carrier actR u)
      (fun ℓ => oddGenL carrier actL (twistL actL u (s ℓ))) := by
  intro extra R r h a c
  exact ⟨RegularFibre.pass_head_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actL (someL (physLetterT T R) x))
      (fun x => pass (someL (physLetterT T R) x)) u _ _ (cutCoupon T R (.evenField r) h) (hL R r h) _ _ _ _ []
      (cutSigIn_evenField T R r) (cutSigOut_evenField T R r) (hpU (r, false)) (oddGenL_carrier hcA)
      (oddGenL_carrier hcA) a c,
    RegularFibre.tail_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actR (someL (physLetterT T R) x)) u
      (cutCoupon T R (.evenField r) h) (hR R r h) _ _ [(physRoles T R).letter (.line r false)] []
      (cutSigIn_evenField T R r) (cutSigOut_evenField T R r) (oddGenR_carrier hcA) (oddGenR_carrier hcA) a c⟩

/-- **The bit law of the odd field** (rule 2 at the odd generator). -/
theorem bit_oddField
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) r o h,
      QPassHead T actL pass R (.oddField r o) h)
    (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) r o h,
      QTailNat T actR R (.oddField r o) h) :
    BitLawOddField T Pp (oddGenL carrier actL u) (oddGenR carrier actR u)
      (fun ℓ => oddGenL carrier actL (twistL actL u (s ℓ))) := by
  intro extra R r o h a c
  exact ⟨RegularFibre.pass_head_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actL (someL (physLetterT T R) x))
      (fun x => pass (someL (physLetterT T R) x)) u _ _ (cutCoupon T R (.oddField r o) h) (hL R r o h) _ _ _ _ []
      (cutSigIn_oddField T R r o) (cutSigOut_oddField T R r o) (hpU (r, !o)) (oddGenL_carrier hcA)
      (oddGenL_carrier (hcX o)) a c,
    RegularFibre.tail_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actR (someL (physLetterT T R) x)) u
      (cutCoupon T R (.oddField r o) h) (hR R r o h) _ _ [(physRoles T R).letter (.line r (!o))] []
      (cutSigIn_oddField T R r o) (cutSigOut_oddField T R r o) (oddGenR_carrier hcA) (oddGenR_carrier (hcX o)) a c⟩

/-- **The left conjunct of the bit law of the exchange** (rule 2 at the odd generator). -/
theorem bit_exch_left
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) ℓ o h,
      QPassHead T actL pass R (.exch ℓ o) h)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o)))) (a c : J₀) :
    cutShape T R Pp (oddGenL carrier actL (twistL actL u (s ℓ))) (cutSigOut T R (.exch ℓ o)) 0 () 0 0 a c *
        cutRoleF T R Pp (.exch ℓ o) h a c =
      cutRoleF T R Pp (.exch ℓ o) h a c *
        cutShape T R Pp (oddGenL carrier actL u) (cutSigIn T R (.exch ℓ o)) 1 () 0 0 a c :=
  RegularFibre.pass_head_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actL (someL (physLetterT T R) x))
    (fun x => pass (someL (physLetterT T R) x)) u _ _ (cutCoupon T R (.exch ℓ o) h) (hL R ℓ o h) _ _ _ _ _
    (cutSigIn_exch T R ℓ o) (cutSigOut_exch T R ℓ o) (hpU ℓ) (oddGenL_carrier (hcX o))
    (oddGenL_carrier (hcX o)) a c

end Laws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
