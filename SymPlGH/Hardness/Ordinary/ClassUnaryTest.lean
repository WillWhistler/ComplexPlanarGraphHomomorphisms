module

public import SymPlGH.Hardness.Ordinary.ClassAdjoinableReal
public import SymPlGH.Problem.Actual.ActualNeutralSchurUnary
public import SymPlGH.Structure.Rectangular.OrdinaryUnaryTest
public import PlanarHom.RootedLoop

/-!
# The unary test for diagonals of adjoinable class matrices

Section 33 and Lemmas 31.2 and 31.3 (a positive even unary is constant on its
support, and the diagonal of either kind of binary is an even unary), on
adjoinable class matrices: the diagonal of a carried class matrix whose
complex reading is real and nonnegative is constant on its support
(`ClassPalette.diag_eq`).

The diagonal is paid as a unary of the palette through the rooted single
loop (`rootedDomainUnaryAppendStructuredFiniteQuery`), and the
uniformity of nonnegative unaries against the zero-free edge
(`paidZeroFreeBlock_uniformProportionalRowUnary`, the core of the ordinary
unary test) gives constancy, since the unary is constant on the row classes
of the edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **The unary test on a carried diagonal**: the diagonal of a carried
class matrix with real nonnegative reading is constant on its support. -/
theorem ClassPalette.diag_eq (Pal : ClassPalette P) (hedge : Pal.Carries (edgeQbar P))
    {R : Matrix (Fin L.order) (Fin L.order) Qbar} (hR : Pal.Carries (classPullback L R))
    (w : Fin L.order → ℝ) (hw : ∀ c, SymPlGH.Bridge.qbarComplexEmbedding (R c c) = w c)
    (hnn : ∀ c, 0 ≤ w c) (nh : ¬ IsTuringHard P) {c d : Fin L.order} (hc : w c ≠ 0)
    (hd : w d ≠ 0) : w c = w d := by
  obtain ⟨le, hle, readE⟩ := hedge
  obtain ⟨lr, hlr, readR⟩ := hR
  obtain ⟨access⟩ := Pal.access
  let G : PlanarHom.MultiGraph (Unit ⊕ Fin 0) (Fin 1) := RootedGraph.singleLoop
  have : Nonempty (Pal.dom Pal.tag) := ⟨⟨classRep P L c, by rw [Pal.full]; trivial⟩⟩
  let paid := TwoSorted.rootedDomainUnaryAppendStructuredFiniteQuery Pal.F.planarHomBasis G
    (fun _ => lr) Fin.elim0 RootedGraph.singleLoop_planar Pal.M Pal.U Pal.dom Pal.B Pal.T Pal.tag
    (fun _ => hlr) access
  let unary := TwoSorted.rootedDomainUnary G (fun _ => lr) Fin.elim0 Pal.M Pal.dom
  have unaryRead (x : Fin q) : unary x = Pal.M lr x x := by
    simp [unary, TwoSorted.rootedDomainUnary, G, RootedGraph.singleLoop]
  let M' := appendOne Pal.M (fun x _ => unary x)
  let U' := appendOne Pal.U unary
  let B' := appendOne Pal.B (fun x y => x = Pal.tag ∧ y = Pal.tag)
  let T' := appendOne Pal.T (· = Pal.tag)
  let mark : Fin (Pal.u + 1) := Fin.last Pal.u
  have markRead : U' mark = unary := appendOne_aux _ _
  have edgeRead : M' (Fin.castAdd 1 le) = Pal.M le := appendOne_old _ _ _
  have edgeEntry (x y : Fin q) : Pal.F.complexEmbedding (Pal.M le x y) =
      P.field.complexEmbedding (P.interaction.table x y) := by
    change SymPlGH.Bridge.qbarComplexEmbedding (Pal.F.intoQbar _) =
      SymPlGH.Bridge.qbarComplexEmbedding (P.field.intoQbar _)
    rw [readE]
    rfl
  have weightAt (x : Fin q) : Pal.F.complexEmbedding (U' mark x) = w (L.rowClass x) := by
    rw [markRead, unaryRead]
    change SymPlGH.Bridge.qbarComplexEmbedding (Pal.F.intoQbar _) = _
    rw [readR]
    exact hw _
  let Sx := {x : Fin q // x ∈ Pal.dom Pal.tag ∧ U' mark x ≠ 0}
  let e := (Fintype.equivFin Sx).symm
  have constant := TwoSorted.paidZeroFreeBlock_uniformProportionalRowUnary P Pal.F M' U' Pal.dom
    B' T' (Fin.castAdd 1 le) mark Pal.tag Pal.tag
    (by change appendOne Pal.B _ (Fin.castAdd 1 le) Pal.tag Pal.tag
        rw [appendOne_old]; exact hle)
    (by change appendOne Pal.T _ (Fin.last Pal.u) Pal.tag
        rw [appendOne_aux])
    (fun x y => by
      rw [edgeRead]
      intro h0
      apply OrdinaryLift.entry_ne_zero (M := edge P) L x.val y.val
      change P.field.complexEmbedding (P.interaction.table x.val y.val) = 0
      rw [← edgeEntry, h0, map_zero])
    e (fun k => w (L.rowClass (e k).val)) (fun k => weightAt _) (fun k => hnn _)
    (fun k k' ⟨γ, hγ, rows⟩ => by
      have same : L.rowClass (e k).val = L.rowClass (e k').val :=
        L.toPeriodicLift.rowClass_eq_of_proportional hγ fun y => by
          have := rows ⟨y, by rw [Pal.full]; trivial⟩
          rw [edgeRead, edgeEntry, edgeEntry] at this
          exact this
      rw [same])
    paid nh
  have live (a : Fin L.order) (ha : w a ≠ 0) : U' mark (classRep P L a) ≠ 0 := by
    intro h0
    have := weightAt (classRep P L a)
    rw [h0, map_zero, classRep_spec] at this
    exact ha (Complex.ofReal_injective this.symm)
  let kc := e.symm ⟨classRep P L c, by rw [Pal.full]; trivial, live c hc⟩
  let kd := e.symm ⟨classRep P L d, by rw [Pal.full]; trivial, live d hd⟩
  have := constant kc kd
  simpa only [kc, kd, Equiv.apply_symm_apply, classRep_spec] using this

end SymPlGH.Hardness.Ordinary
