module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjVector
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The transport of the realization of a map at the pair (Lemma 15.17, the base change)

Lemma 15.17 (in its proof, the base change) and Section 15.

The realization of a map at the pair is the map conjugated by the identifications of the readings of the words of
the realization lists with their realization words; these words are realized by coherence isomorphisms, so its
transport is the transport of the map read along the identifications of the base words
(`cellTransport_realizeWire`), and so is its compressed full transport (`cmpFM_realizeWire`). A map with the opened
transport of the slot conjugate of the realization of an actual map has the slot conjugate of the transport of the map
as its transport (`cellTransport_of_openedTr_conj`), the form taken by `baseNat_otwist_realNatAt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker


namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.crWord Notation.BBY Notation.PcY Notation.TPk

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


open scoped Notation.BWY

/-- The adjoint of an identification of objects is the inverse identification. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.adjoint_eqToHom {Cc : Type*} [Category Cc] [Preadditive Cc]
    [Linear ℂ Cc] (d : SymPlGH.ComplexDagger Cc) {a b : Cc} (h : a = b) : d.adjoint (eqToHom h) = eqToHom h.symm := by
  subst h
  rw [eqToHom_refl]
  exact d.adjoint_id _

/-- The transport of a map conjugated by identifications of words is the transport reindexed at both ends. -/
theorem cellTransportE_eqToHom_conj {u u' v v' u₀ v₀ : EWY} (a : u = u₀) (b : u₀ = u') (f : u' ⟶ v')
    (c : v' = v₀) (d' : v₀ = v) :
    cellTransportE Y (eqToHom a ≫ ((eqToHom b ≫ f ≫ eqToHom c) ≫ eqToHom d')) =
      reix (Equiv.cast (congrArg (fun w => Fine.wordTy (YB) ((BWY) w)) (a.trans b)))
        (Equiv.cast (congrArg (fun w => Fine.wordTy (YB) ((BWY) w)) (c.trans d').symm)) (cellTransportE Y f) := by
  subst a b c d'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext ⟨_, _⟩ ⟨_, _⟩
  rfl

/-- **The transport of the realization of a map at the pair** is the transport of the map read along the
identifications of the base words of the realization lists (Lemma 15.17, the base change). -/
theorem cellTransport_realizeWire {V W : Detectors.Alpha.AWords (LObjY)} (g : V ⟶ W) :
    (CTY) (Y.realizeWire g).hom = reix (rwordCast Y V).symm (rwordCast Y W).symm ((CTY) g) := by
  have hV : wireListWord Y ((AlphY).rword V) = wire (LObjY) ((AlphY).rword V) :=
    wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _
  have hW : wireListWord Y ((AlphY).rword W) = wire (LObjY) ((AlphY).rword W) :=
    wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _
  have e0 : (AlphY).realize (Y.realizeWire g).hom.hom =
      (EDagY).adjoint ((AlphY).rincl (wireListWord Y ((AlphY).rword V))) ≫
        ((eqToHom (Y.wire_aread ((AlphY).rword V)) ≫ (AlphY).realize g.hom ≫
          eqToHom (Y.wire_aread ((AlphY).rword W)).symm) ≫ (AlphY).rincl (wireListWord Y ((AlphY).rword W))) :=
    rfl
  have e1 := e0.trans (congrArg₂ (fun A B => A ≫ ((eqToHom (Y.wire_aread ((AlphY).rword V)) ≫ (AlphY).realize g.hom ≫
      eqToHom (Y.wire_aread ((AlphY).rword W)).symm) ≫ B))
    ((congrArg (EDagY).adjoint (rincl_eq_of_wire Y _ _ hV)).trans
      (Fine.adjoint_eqToHom (EDagY).toComplexDagger _))
    (rincl_eq_of_wire Y _ _ hW))
  exact (congrArg (cellTransportE Y) e1).trans (cellTransportE_eqToHom_conj Y _ _ _ _ _)

/-- The slot conjugate of a reindexed map is the reindexed slot conjugate. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.kronConj_reix {X₁ Y₁ Z₁ Y₂ Z₂ : Type} [Fintype X₁] [DecidableEq X₁]
    [Fintype Y₁] [DecidableEq Y₁] [Fintype Z₁] [DecidableEq Z₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Z₂]
    [DecidableEq Z₂] (α : Matrix X₁ X₁ ℂ) (eu : Y₂ ≃ Y₁) (ev : Z₂ ≃ Z₁) (f : Matrix (X₁ × Z₁) (X₁ × Y₁) ℂ) :
    kronConj α (reix eu ev f) = reix eu ev (kronConj α f) := by
  have hZ : (α ⊗ₖ (1 : Matrix Z₂ Z₂ ℂ)) = (α ⊗ₖ (1 : Matrix Z₁ Z₁ ℂ)).submatrix
      ((Equiv.refl X₁).prodCongr ev) ((Equiv.refl X₁).prodCongr ev) := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp [Matrix.one_apply]
  have hY : (α ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = (α ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ)).submatrix
      ((Equiv.refl X₁).prodCongr eu) ((Equiv.refl X₁).prodCongr eu) := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp [Matrix.one_apply]
  unfold kronConj reix
  rw [hZ, hY, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- The realization of an actual map at the pair is actual. -/
theorem realizeWire_act_cell {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    (onePairRead Y).act (Y.realizeWire g) :=
  (EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
    ((EActY).comp_mem (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg)
      (ReadWords.eqToHom_mem (EActY) _))

/-- **The compressed full transport of the realization of an actual map at the pair** is the transport of the map
read along the identifications of the base words of the realization lists. -/
theorem cmpFM_realizeWire {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    cmpFM Y (Y.realizeWire g) = reix (rwordCast Y V).symm (rwordCast Y W).symm ((CTY) g) :=
  (cellTransport_of_openedTr Y (openedTr_of_act Y (realizeWire_act_cell Y hg)).1).symm.trans
    (cellTransport_realizeWire Y g)

/-- **The transport of a map with the opened transport of the slot conjugate of the realization of an actual map**
is the slot conjugate of the transport of the map read along the identifications of the base words. -/
theorem cellTransport_of_openedTr_conj {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    {ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword W)}
    (hψ : OpenedTr Y ψ (kronConj (Y.O.res.α g₀) (cmpFM Y (Y.realizeWire g)))) :
    (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y W).symm (kronConj (Y.O.res.α g₀) ((CTY) g)) :=
  (cellTransport_of_openedTr Y hψ).trans ((congrArg (kronConj (Y.O.res.α g₀)) (cmpFM_realizeWire Y hg)).trans
    (Fine.kronConj_reix _ _ _ _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
