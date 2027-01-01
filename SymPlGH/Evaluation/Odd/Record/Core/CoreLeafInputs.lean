module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Row.RowReach
public import SymPlGH.Evaluation.Odd.Record.Row.RowOutputs

/-!
# The inputs of the block of an island core at its visits

Lemma 14.36 (every requested column stays in `C_0`; a change of column at a tensor runs through
an old word), Lemma 14.36, read in the labelled frame of Section 14.

At a tensor product `f ⊗ g` of the walk of an island core, a column reached at the right lift of the tensor product
goes, through a nonzero entry of the right arm, to the output left block of the representative of the entry, read at
the left lift of the output of `g`. When that block is the left block at the column of a selected word of line letters
read from the left lift of the output (the entry represents the row of `g` at the lifts), it is reached
(`LiftedLetters.Reached.append`): `coreTensor_reached`, the reached output left blocks of `coreSegHyps_route`.

The classes of the word tables of a core are the visible classes of a family of word classes (`WordClasses`), with
the representative block of a class as its block: a block of a class lies with the representative of the class in the
class (`WordClasses.classOf_rep_of`), the field `hrep` of the word tables (`coreSegWordTables_of_classes`).

A node of the walk of the text is read as a visit of the walk of a core at the label and the twist `1` with the output
at the lifts of the node as its output selected word (`CoreVisit.ofRow`), whose words are the selected output words of
the node (`CoreVisit.den_ofRow_sv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

section Reach

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (T : LiftedLetters R n H) (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin S.coupons → Bool) (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
  (D : (Fin N → Fin q) → Prop)

end Reach

section Classes

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {T : LiftedLetters R n H} (VC : WordClasses T M) (Wk : CoreWalk R S H d mv (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val) (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool) (carries : Fin S.coupons → Bool)

/-- **The word tables of a core at the visible classes of a family of word classes** (Section 12): the
classes of the word tables are those of the family, the representative block of a class its block, so the
representative of a class lies in the class at every lift; the bounds and the identities of the outer identities and
of the word subdivisions are those of the tables at the keys of the visits. -/
theorem coreSegWordTables_of_classes
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin VC.classes → (Fin N → Fin q) → Prop)
    (rel : ℕ → (Fin N → Fin q) → Prop) (Lb : ℕ)
    (idIdx wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin VC.classes → ℕ)
    (colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks))
    (dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop) (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
    (identLt : ∀ c off ρ s col K, coreKind localL stripL leafL c = .ident → idIdx c off ρ s col K < Lb)
    (identO : ∀ w tv st, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .ident → ∀ col K z,
        oc w col K z ↔ D z ∧ rel (idIdx w.row.node w.row.off w.row.ρ w.s col K) z)
    (stripLt : ∀ c off ρ s col K, coreKind localL stripL leafL c = .strip → wtIdx c off ρ s col K < Lb)
    (hwt : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col K z, ok w.row.ρ col →
        (rel (wtIdx (.comp f g) w.row.off w.row.ρ w.s col K) z ↔ D z ∧ dg w z ∧
          (colMap w z col).bind (VC.classOf (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ) = some K))
    (hwt0 : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col K z,
        rel (wtIdx (.comp f g) w.row.off w.row.ρ w.s col K) z → ok w.row.ρ col)
    (hcov : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z b, D z → ok w.row.ρ col →
        colMap w z col = some b →
          (VC.classOf (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ b).isSome) :
    CoreSegWordTables Wk Ev ok D localL stripL leafL VC.classes carries oc rel Lb idIdx wtIdx
      (fun K => (VC.rep K).2) VC.classOf colMap dg p₀ where
  identLt := identLt
  identO := identO
  stripLt := stripLt
  hwt := hwt
  hwt0 := hwt0
  hcov := hcov
  hrep _ _ _ _ _ _ _ _ b K h := VC.classOf_rep_of _ b K h

end Classes

section Rows

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (Wk : CoreWalk R S H d mv Z)

/-- **A node of the walk of the text as a visit of the walk of a core** (Lemmas 14.36 and 14.37): at the label
and the twist `1`, with the output at the lifts of the node on its input moved by the label `1` as its output selected
word. -/
def CoreVisit.ofRow (v : RowVisit S H Z (fun z => (Wk.AL z).Sel) d) : CoreVisit.Of Wk :=
  ⟨v, 1, fun _ => 1, fun z => outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) (Wk.HoutL z) v.node (v.y z) v.off v.ρ
    ((Wk.AL z).move 1 (permLift (Wk.inProgram v.node) v.ρ) (v.σ z))⟩

/-- **The output selected word of a node read as a visit is the selected output word of the node.** -/
theorem CoreVisit.den_ofRow_sv (v : RowVisit S H Z (fun z => (Wk.AL z).Sel) d) (z : Z) :
    (Wk.AL z).den ((CoreVisit.ofRow Wk v).sv z) =
      v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z := rfl

end Rows

end SymPlGH.Evaluation.Odd.Record
