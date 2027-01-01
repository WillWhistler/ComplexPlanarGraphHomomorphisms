module

public import SymPlGH.Even.Direct.Route.RouteFrameAt
public import SymPlGH.Problem.Native.NativeReferenceResidual

/-!
# The exchanges of the entrance of the route are determined (Sections 13 and 14)

The passages among the label wires of the family of Section 14 are fixed by what they do at one vector for each
label (rigidity, Section 13): a self-passage fixes the copying tensor, and a passage through a side algebra carries
the base label past every vector. So two entrances of the route of one datum have the same exchanges
(`RouteEntrance.exchange_unique`), and their code families have the same crossings (`routeFamily_cross_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- A matrix that fixes the copy map fixes every base vector of the diagonal. -/
theorem mulVec_single_diag_of_fixesCopy {Z : Type} [Fintype Z] [DecidableEq Z] (E : Matrix (Z × Z) (Z × Z) ℂ)
    (h : E * copyMatrix Z = copyMatrix Z) (b : Z) :
    E *ᵥ (Pi.single (b, b) 1 : Z × Z → ℂ) = Pi.single (b, b) 1 := by
  have col : copyMatrix Z *ᵥ (Pi.single b 1 : Z → ℂ) = Pi.single (b, b) 1 := by
    funext kl
    rw [Matrix.mulVec_single_one]
    obtain ⟨k, l⟩ := kl
    by_cases e : k = b ∧ l = b
    · obtain ⟨rfl, rfl⟩ := e
      simp [copyMatrix]
    · have ne : (k, l) ≠ (b, b) := fun h' => e ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
      simp [copyMatrix, e, ne]
  rw [← col, Matrix.mulVec_mulVec, h]

/-- The adjoint of an isometry undoes it. -/
theorem mulVec_adjoint_of_iso {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (E : Matrix m n ℂ)
    (iso : Eᴴ * E = 1) (v : n → ℂ) (w : m → ℂ) (h : E *ᵥ v = w) : Eᴴ *ᵥ w = v := by
  rw [← h, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]

/-- **Rigidity at the entrance of the route** (Section 13, rigidity): a placed exchange of the code `s` through the
code `t` that agrees with the exchange of the entrance at one vector `e_{α(b)} ⊗ e_b` for every label `b` of `t` is
the exchange of the entrance. -/
theorem RouteEntrance.exchange_eq_of_anchor (X : RouteEntrance D DL DR C) (s t : EntranceCode)
    (Y : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
    (anchor : EntranceCodeType D (L := L) (T := T) DR t → EntranceCodeType D (L := L) (T := T) DR s)
    (agree : ∀ b, (X.ex s t).exchange *ᵥ Pi.single (anchor b, b) 1 = Y.exchange *ᵥ Pi.single (anchor b, b) 1) :
    (X.ex s t).exchange = Y.exchange := by
  have := entranceCodeType_nonempty D DL DR s
  have := entranceCodeType_nonempty D DL DR t
  obtain ⟨p⟩ := X.probes s
  obtain ⟨p'⟩ := X.probes t
  exact ((X.ex s t).eq_of_cofacialPlacedAnchors Y p.chartIso p'.chartIso p.reversedWord p.chartDual
    p.copy p.copyScale p.copyLive p.copyRead X.M X.conjK X.keep X.edge X.left X.right (X.finite _ _) anchor
    agree).1

omit [Nonempty (Fin q)] in
/-- The exchange of `Q_R` through a code carries the root of `Q_R` past every label. -/
theorem RouteEntrance.right_root (X : RouteEntrance D DL DR C) (t : EntranceCode)
    (b : EntranceCodeType D (L := L) (T := T) DR t) :
    (X.ex .right t).exchange *ᵥ
        (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), b) 1 :
          EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
      Pi.single (b, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 := by
  rw [X.opposite t .right]
  exact mulVec_adjoint_of_iso _ (X.ex t .right).iso _ _ (X.colR t b)

omit [Nonempty (Fin q)] in
/-- The exchange of `Q_L` through a code carries the root of `Q_L` past every label. -/
theorem RouteEntrance.left_root (X : RouteEntrance D DL DR C) (t : EntranceCode)
    (b : EntranceCodeType D (L := L) (T := T) DR t) :
    (X.ex .left t).exchange *ᵥ
        (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), b) 1 :
          EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
      Pi.single (b, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 := by
  rw [X.opposite t .left]
  exact mulVec_adjoint_of_iso _ (X.ex t .left).iso _ _ (X.colL t b)

/-- **A placed exchange of `Q_R` through a code that carries the root past every label is the exchange of the
entrance.** -/
theorem RouteEntrance.right_exchange_eq (X : RouteEntrance D DL DR C) (t : EntranceCode)
    (Y : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord .right) (entranceCodeWord t) (entranceCodeChart D DL DR C .right)
      (entranceCodeChart D DL DR C t))
    (hY : ∀ b : EntranceCodeType D (L := L) (T := T) DR t, Y.exchange *ᵥ
        (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), b) 1 :
          EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
      Pi.single (b, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1) :
    (X.ex .right t).exchange = Y.exchange :=
  X.exchange_eq_of_anchor .right t Y (fun _ => (DR.root : EntranceCodeType D (L := L) (T := T) DR .right))
    fun b => (X.right_root t b).trans (hY b).symm

/-- **A placed exchange of `Q_L` through a code that carries the root past every label is the exchange of the
entrance.** -/
theorem RouteEntrance.left_exchange_eq (X : RouteEntrance D DL DR C) (t : EntranceCode)
    (Y : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord .left) (entranceCodeWord t) (entranceCodeChart D DL DR C .left)
      (entranceCodeChart D DL DR C t))
    (hY : ∀ b : EntranceCodeType D (L := L) (T := T) DR t, Y.exchange *ᵥ
        (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), b) 1 :
          EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
      Pi.single (b, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1) :
    (X.ex .left t).exchange = Y.exchange :=
  X.exchange_eq_of_anchor .left t Y (fun _ => (DL.root : EntranceCodeType D (L := L) (T := T) DR .left))
    fun b => (X.left_root t b).trans (hY b).symm

/-- **A placed self-exchange of a code that fixes the copy map is the exchange of the entrance.** -/
theorem RouteEntrance.self_exchange_eq (X : RouteEntrance D DL DR C) (s : EntranceCode)
    (Y : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord s) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C s))
    (hY : Y.exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
      copyMatrix (EntranceCodeType D (L := L) (T := T) DR s)) :
    (X.ex s s).exchange = Y.exchange :=
  X.exchange_eq_of_anchor s s Y id fun b =>
    (mulVec_single_diag_of_fixesCopy _ (X.fixes s) b).trans (mulVec_single_diag_of_fixesCopy _ hY b).symm

theorem RouteEntrance.exchange_unique_right (X X' : RouteEntrance D DL DR C) (t : EntranceCode) :
    (X.ex .right t).exchange = (X'.ex .right t).exchange :=
  X.right_exchange_eq t (X'.ex .right t) (X'.right_root t)

theorem RouteEntrance.exchange_unique_left (X X' : RouteEntrance D DL DR C) (t : EntranceCode) :
    (X.ex .left t).exchange = (X'.ex .left t).exchange :=
  X.left_exchange_eq t (X'.ex .left t) (X'.left_root t)

theorem RouteEntrance.exchange_unique_self (X X' : RouteEntrance D DL DR C) (s : EntranceCode) :
    (X.ex s s).exchange = (X'.ex s s).exchange :=
  X.self_exchange_eq s (X'.ex s s) (X'.fixes s)

/-- **The exchanges of the entrance of the route are determined** (Section 13, rigidity; Section 14, the passages
among the wires of the family): two entrances of the route of one datum have the same exchange of every code
through every code. -/
theorem RouteEntrance.exchange_unique (X X' : RouteEntrance D DL DR C) (s t : EntranceCode) :
    (X.ex s t).exchange = (X'.ex s t).exchange := by
  cases s
  · exact X.exchange_unique_right X' t
  · exact X.exchange_unique_left X' t
  · cases t
    · rw [X.opposite .right .classCode, X'.opposite .right .classCode, X.exchange_unique_right X' .classCode]
    · rw [X.opposite .left .classCode, X'.opposite .left .classCode, X.exchange_unique_left X' .classCode]
    · exact X.exchange_unique_self X' .classCode

variable [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The crossing of two codes of the family of the route is the exchange of their physical codes. -/
theorem routeFamily_cross (X : RouteEntrance D DL DR C) (s t : VariantCode D DL DR C) :
    (routeFamily X).cross s t = (X.ex (LocalCode.forget s) (LocalCode.forget t)).exchange :=
  rfl

/-- **The crossings of the family of the route are determined**: two entrances of the route of one datum have the
same crossing of every code of the family through every code. -/
theorem routeFamily_cross_unique (X X' : RouteEntrance D DL DR C) (s t : VariantCode D DL DR C) :
    (routeFamily X).cross s t = (routeFamily X').cross s t :=
  X.exchange_unique X' (LocalCode.forget s) (LocalCode.forget t)

end SymPlGH.Record.Direct
