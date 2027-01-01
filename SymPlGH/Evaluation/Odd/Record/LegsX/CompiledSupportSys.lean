module

public import SymPlGH.Evaluation.Odd.Record.CompiledSupport
public import SymPlGH.Evaluation.Odd.Record.GoodExpand
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedCapCompileSys
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.TermAdjointsCaps
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepFamily
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameRays
public import SymPlGH.Evaluation.Odd.Record.AlgebraAtomSplit
public import SymPlGH.Geometry.PlaneTreeTwoProgram
public import SymPlGH.Geometry.ContourPrograms

/-!
# The compilation and its support data at the fused datum with any reader system

See Section 15.

At the fused datum with any reader system on the fused pairs (`ResolvedChargedData.fusedInputsSys`), in particular at
the refined fused datum whose readers are the pieces of the head cuts: the fused table compilation capped by the
genuine dualities (`rnatCompilationSys`), its natural caps and letter caps, the adjoint expressions of its coupons
(`rnatAdjointsAtSys`), and its support data from the frame parts, the scalar at the root and the programs of the cap
tests (`compiledSupport_of_capTestPhysSys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (srt : Fin 2 → X.base.sorts)
  (rs : (k : Fin 2) → ReaderSystem X.base.slots (srt k))
  (reader : ∀ j, Fin (rs j).n →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K)
  (hR : ((X.pairGroupingSys srt rs reader).fuseData).ReaderLaws)

/-- **The compilation of the record at the fused datum** (for Lemma 15.23): the fused table compilation
of a plane tree program of the odd contexts, capped by the genuine dualities. -/
def rnatCompilationSys : ReadRecordCompilationProgram (period := period) (X.fusedInputsSys srt rs reader hR).ι
    (X.fusedInputsSys srt rs reader hR).datum (X.fusedInputsSys srt rs reader hR).root :=
  X.fusedTableCompilationSys srt rs reader
    (Classical.choice (Geometry.nonempty_planeTreeProgram_odd X.ι Geometry.mapContourProgram))

/-- **The caps of the compilation at the fused datum are natural** (for Lemma 15.23). -/
theorem rnatCompilation_naturalSys : ∀ x, ∃ (w : List (Fin (X.fusedInputsSys srt rs reader hR).datum.letters))
    (t : Expr (X.fusedInputsSys srt rs reader hR).datum.signature [] w)
    (c : Expr (X.fusedInputsSys srt rs reader hR).datum.signature w []),
    (X.rnatCompilationSys srt rs reader hR).expr x = Expr.comp (Bend.readAll t) c ∧
      (X.fusedInputsSys srt rs reader hR).datum.CapsUse
        ((X.fusedInputsSys srt rs reader hR).datum.NaturalCoupon (X.fusedInputsSys srt rs reader hR).laws) c := by
  intro x
  refine X.fusedCapCompilation_naturalSys srt rs reader _ ?_ (X.fusedInputsSys srt rs reader hR).laws x
  exact fun y => X.tableCompilation_letterCaps _ y

/-- **The expressions of the fused compilation are read tree states followed by cap systems of letter caps**
(for Lemma 15.23), with the expanded tree state as the tree state of the fused datum. -/
theorem fusedCapCompilation_letterCapsSys {ι : D.presentation.field.K →ₐ[ℚ] X.L.K} {root : X.L.K}
    (C : ReadRecordCompilationProgram (period := period) ι (X.base.bendDatum X.base_dual_dual) root)
    (hC : ∀ x, ∃ (w : List (Fin (X.base.bendDatum X.base_dual_dual).letters))
      (t : Expr (X.base.bendDatum X.base_dual_dual).signature [] w)
      (c : Expr (X.base.bendDatum X.base_dual_dual).signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧
        (X.base.bendDatum X.base_dual_dual).CapsUse (X.base.bendDatum X.base_dual_dual).IsLetterCap c)
    (x : OddContext D period ι) :
    ∃ (w : List (Fin ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).letters))
      (t : Expr ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature [] w)
      (c : Expr ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature w []),
      (X.fusedCapCompilationSys srt rs reader C hC).expr x = Expr.comp (Bend.readAll t) c ∧
        ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).CapsUse
          ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).IsLetterCap c := by
  obtain ⟨w, t, c, he, hc⟩ := X.fusedCapCompilation_exprSys srt rs reader C hC x
  exact ⟨_, _, c, he, hc⟩

/-- **The expressions of the compilation at the fused datum are read tree states followed by cap systems of letter
caps** (for Lemma 15.23). -/
theorem rnatCompilation_letterCapsSys : ∀ x, ∃ (w : List (Fin (X.fusedInputsSys srt rs reader hR).datum.letters))
    (t : Expr (X.fusedInputsSys srt rs reader hR).datum.signature [] w)
    (c : Expr (X.fusedInputsSys srt rs reader hR).datum.signature w []),
    (X.rnatCompilationSys srt rs reader hR).expr x = Expr.comp (Bend.readAll t) c ∧
      (X.fusedInputsSys srt rs reader hR).datum.CapsUse (X.fusedInputsSys srt rs reader hR).datum.IsLetterCap c := by
  intro x
  refine X.fusedCapCompilation_letterCapsSys srt rs reader _ ?_ x
  exact fun y => X.tableCompilation_letterCaps _ y

/-- **The adjoint expressions of the coupons of the compilation at the fused datum** (Section 15): adjoint expressions
of the coupons of the datum with their sources, every coupon of every expression of the compilation with one. -/
def RNatAdjointsAtSys : Prop :=
  ∃ (A : (X.fusedInputsSys srt rs reader hR).datum.TermAdjoints (X.fusedInputsSys srt rs reader hR).laws)
    (_ : AdjSources A (X.fusedInputsSys srt rs reader hR).code (X.fusedInputsSys srt rs reader hR).hr),
    ∀ x, A.Good ((X.rnatCompilationSys srt rs reader hR).expr x)

/-- **Every coupon of every expression of the compilation has an adjoint expression** (Lemma 15.23, reflection using
the pivotal identification; reflection takes the adjoint, Section 13): at the fused datum with rotations the partner
coupon of every coupon is an expression of its adjoint, and the cup of the dual letter that of a letter cap
(`Grouping.fusedTermAdjoints`, by the pivotal bends of the fused datum); the expressions of the compilation are the
readers on an expanded tree state, whose coupons are images of coupons, followed by a cap system of letter caps
(`ReadRecordCompilationProgram.good_of_expandedCaps`). -/
theorem rnatAdjointsAtSys : X.RNatAdjointsAtSys srt rs reader hR := by
  have hconj : ∀ z, (X.base.bendDatum X.base_dual_dual).conj ((X.base.bendDatum X.base_dual_dual).conj z) = z :=
    ExpansionTable.conj_conj_of_embedding X.hconj
  refine ⟨(X.pairGroupingSys srt rs reader).fusedTermAdjoints hconj (X.fusedInputsSys srt rs reader hR).laws
      (X.fusedBend_pivotalBends'Sys srt rs reader),
    (X.pairGroupingSys srt rs reader).fusedAdjSources hconj _ _ (X.fusedInputsSys srt rs reader hR).code
      (X.fusedInputsSys srt rs reader hR).hr, fun x => ?_⟩
  exact ReadRecordCompilationProgram.good_of_expandedCaps (X.rnatCompilationSys srt rs reader hR)
    (X.fusedLegMapSys srt rs reader)
    _ (fun k => (X.pairGroupingSys srt rs reader).fusedTermAdjoints_good_emb hconj _ _ k)
    (fun _ hk => (X.pairGroupingSys srt rs reader).fusedTermAdjoints_good_cap hconj _ _ hk)
    (X.fusedCapCompilation_exprSys srt rs reader _ fun y => X.tableCompilation_letterCaps _ y) x

/-- **The support data of the compilation at the fused datum** (Lemmas 15.18, 15.19 and 15.23,
Theorems 13.30 and 15.20): from
the frame parts, the scalar at the root and the programs of the cap tests on the record legs; the star of the root,
the bends, the caps of the compilation, the adjoint expressions of its coupons and the programs of the cap order are
those of the fused datum. -/
theorem compiledSupport_of_capTestPhysSys {q' : ℕ} (hq : 0 < q')
    (CL : RecordCodeLegs (X.fusedInputsSys srt rs reader hR).datum (X.fusedInputsSys srt rs reader hR).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys srt rs reader hR).datum q')
    (closure : PhysicalClosure PF (X.fusedInputsSys srt rs reader hR).laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape (X.fusedInputsSys srt rs reader hR).datum.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range
        (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hRS : (X.fusedInputsSys srt rs reader hR).datum.RootScalarAt (X.fusedInputsSys srt rs reader hR).laws)
    (hprog : CapTestPhysPrograms (X.fusedInputsSys srt rs reader hR) (X.rnatCompilationSys srt rs reader hR) CL) :
    (X.fusedInputsSys srt rs reader hR).CompiledSupport := by
  obtain ⟨A, S, hgood⟩ := X.rnatAdjointsAtSys srt rs reader hR
  have hself := star_eq_of_centralIdem (X.fusedInputsSys srt rs reader hR).laws
    (X.fusedInputsSys srt rs reader hR).laws.root_central (X.fusedInputsSys srt rs reader hR).laws.root_idem
  have hb : (X.fusedInputsSys srt rs reader hR).datum.StandardBends := X.fusedBend_standardBendsSys srt rs reader
  have hpiv : (X.fusedInputsSys srt rs reader hR).datum.PivotalBends' := X.fusedBend_pivotalBends'Sys srt rs reader
  have hs : (X.fusedInputsSys srt rs reader hR).datum.Snake := X.fusedBend_snakeSys srt rs reader
  exact ⟨q', hq, CL, PF, closure, top, finite, hRS, hself, hb, hpiv, A, S, X.rnatCompilationSys srt rs reader hR,
    X.rnatCompilation_naturalSys srt rs reader hR, X.rnatCompilation_letterCapsSys srt rs reader hR, hgood, hprog,
    capOrderPrograms_of_compilation (X.fusedInputsSys srt rs reader hR) hq CL
      (planarFamily_rays_finite_of_physical closure top finite (q' * q')) hs hb hpiv hRS hself S
      (X.rnatCompilationSys srt rs reader hR) (X.rnatCompilation_naturalSys srt rs reader hR) hgood⟩

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
