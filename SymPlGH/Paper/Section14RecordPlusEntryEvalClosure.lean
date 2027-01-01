module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalCap
public import SymPlGH.Even.Direct.Route.RouteTypedClosure

/-!
# The closures of the charts of the bank currents in `D⁺` are natural at the typed datum (Section 14.10)

At the typed datum of `D⁺`, the closure `[Nᵛ] → [Aᵛ, A]` of a chart of a bank current, at any nonzero scale `κ` of
the conjugate coordinates of the current (the orthonormal chart and the unnormalised chart differ by the candidate
scale), has the gate data of a closure at every code (`plusTD_closeGateData`, by `closure_square_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Record.Direct.EvenTableLetters

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The typed closure of the chart of a current in `D⁺` has its gate data at every code, at every scale**: the dual current at the right lift `ρ` reads the mates of the passage of the local
code `ρ t` through the current, the two rails read the passage of that code through their strand, and the square is
the closure square of the cable of that passage at the scale `κ`. -/
theorem plusTD_closeGateData (s : Bool) (M : TableBank DL DR s) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (t : VariantCode D DL DR C) (κ : (routeLetters X).K.K) (G : List ℕ → List ℕ → (routeLetters X).K.K)
    (hG : ∀ y₁ y₂ z (h₁ : y₁ < q) (h₂ : y₂ < q), z < (routeLetters X).dim ((routeLetters X).bankN s M) →
      (routeLetters X).K.complexEmbedding (G [y₁, y₂] [z]) =
        (routeLetters X).K.complexEmbedding (κ * star ((routeLetters X).bankCoord s M z ⟨y₂, h₂⟩ ⟨y₁, h₁⟩))) :
    (plusTD X R ex).CloseGateData t
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeLetters X).bankN s M, true) ρ)
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand s, true) ρ)
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand s, false) ρ) G := by
  have hNo : (routeLetters X).bankN s M ∈ (routeLetters X).oldLetters := (routeLetters X).bankKey_mem s M
  have hNn : (routeLetters X).bankN s M ∈ (routeKeyData X R).names := routeNames_old X R _ hNo
  have hpp : (routeLetters X).Ts.size (LocalCode.forget t) =
      (routeLetters X).Ts.size (LocalCode.forget (LocalCode.relabel ρ t)) := by
    rw [LocalCode.forget_relabel]
  obtain ⟨hdA, blockA⟩ := plusTD_railBlock X R ex s true ρ t
  obtain ⟨hdA', blockA'⟩ := plusTD_railBlock X R ex s false ρ t
  have hdimN : (plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      ((routeLetters X).bankN s M, true) ρ)) = (routeLetters X).dim ((routeLetters X).bankN s M) := by
    rw [EvenDatumCore.dim_lo _ (typedName_mem _ hNn _)]
    exact (typedDimOf_typedName _ _ _ _).trans (routeTable_dim_old X R hNo)
  have hM := (routeLetters X).localCodePass_magic X.fixed X.finite (LocalCode.relabel ρ t)
  refine ⟨(routeLetters X).Ts.size (LocalCode.forget t), (routeLetters X).dim ((routeLetters X).bankN s M), q, q,
    (routeLetters X).Ts.eZ (LocalCode.forget t),
    fun i j y z => (routeLetters X).K.complexEmbedding ((routeLetters X).localCodePass
      (keyVariantReads D DL DR C X.fixed X.finite) (LocalCode.relabel ρ t) ((routeLetters X).bankN s M, true) i j y z),
    fun i j y z => (routeLetters X).localPassage s (LocalCode.relabel ρ t) y i j z,
    fun i j y z => (routeLetters X).localPassage s (LocalCode.relabel ρ t) y i j z,
    fun y₁ y₂ z => (routeLetters X).K.complexEmbedding κ *
        star ((routeLetters X).K.complexEmbedding
          ((routeLetters X).strandCoord s ((routeLetters X).bankN s M) z y₂ y₁)),
    hdimN, hdA, hdA', fun l k y z => ?_, blockA, blockA', ?_, ?_⟩
  · exact (routeLetters X).typedDatum_identified X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right
      X.conjK X.keep X.finite (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
      (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
        (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
      (fun c => typedCouponTable (plusCore X R ex).couponTable
        (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
      (plusCore X R ex).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeLabelledName_identified X R)
      ((routeLetters X).bankN s M, true) hNn hNo ρ t l k y z
  · intro y₁ y₂ z h₁ h₂ hz
    rw [hG y₁ y₂ z h₁ h₂ hz, map_mul, (routeLetters X).star_emb,
      ← (routeLetters X).strandCoord_bank_coord s M z ⟨y₂, h₂⟩ ⟨y₁, h₁⟩]
  · intro i j hi hj y₁ y₂ z h₁ h₂ hz
    have hcd : ∀ w : ℕ, (routeLetters X).localCodePass (keyVariantReads D DL DR C X.fixed X.finite)
        (LocalCode.relabel ρ t) ((routeLetters X).bankN s M, true) i j w z =
          (routeLetters X).localCodePass (keyVariantReads D DL DR C X.fixed X.finite)
            (LocalCode.relabel ρ t) ((routeLetters X).bankN s M, false) j i z w :=
      fun w => (routeLetters X).localCodePass_dual X.fixed X.finite _ hNo i j w z
    simp only [hcd]
    exact closure_square_smul (q := q) (p := (routeLetters X).Ts.size (LocalCode.forget t))
      (d := (routeLetters X).dim ((routeLetters X).bankN s M))
      ((routeLetters X).localPassage s (LocalCode.relabel ρ t))
      (fun a u v => (routeLetters X).K.complexEmbedding
        ((routeLetters X).strandCoord s ((routeLetters X).bankN s M) a u v))
      (fun j i a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).localCodePass
        (keyVariantReads D DL DR C X.fixed X.finite) (LocalCode.relabel ρ t) ((routeLetters X).bankN s M, false)
          j i a' a))
      (fun f x l y => (routeLetters X).localPassage_reflect s _ f.isLt (lt_of_lt_of_eq l.isLt hpp)
        (lt_of_lt_of_eq y.isLt hpp) x.isLt)
      (fun f x l y => ((routeLetters X).localPassage_unitary s (LocalCode.relabel ρ t)).hermitian f
        ⟨l, lt_of_lt_of_eq l.isLt hpp⟩ ⟨y, lt_of_lt_of_eq y.isLt hpp⟩ x)
      (fun j i a' a => hM.selfAdjoint ((routeLetters X).bankN s M, false) hNo j i a' a)
      (fun j i a u v => (routeLetters X).localPassage_current_keeps X.fixed X.finite s _ M hpp j i a u v)
      _ ⟨i, hi⟩ ⟨j, hj⟩ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ⟨z, hz⟩

end SymPlGH.Paper.Section14Record
