module

public import SymPlGH.Paper.Section14RecordAssemblyFinalTable
public import SymPlGH.Paper.Section14RecordAssemblyPartsEvery
public import SymPlGH.Paper.Section14RecordTableLedgerSum
public import SymPlGH.Paper.Section14TableRoot

/-!
# Lemma 14.34 (Table) at the table of the data of the expansion

The table of the closed diagram, stated at the construction of Lemma 14.23 (`Section14Concrete`): the closed record
`r` of an outcome of the run, its expansion `D⁺ = Record.plus`, the data `plusDataKit` of the expansion, and its table
`PlusData.F`.

* `PlusData.wireNumbers`: the numbers of the family that a label at the start of a run on a letter can name, the
  numbers of the wire of the position. At the data of the expansion these are slots of the sort of the typed letter
  (`plusDecodeStart_slot`).
* `PlusData.F_ne_zero_blocks`: at a nonzero entry the labels at every leaf are the values of a bijection of the
  numbers, and the label of every run lies in the wire of its position.
* `PlusData.plusValue`: the value `Z(D⁺)` of a closed expansion. `PlusData.sum_F` gives `∑_z F(z) = Z(D⁺)`.
* `TableAt`: the clauses of Lemma 14.34 at an outcome. `Section14Pieces.tableAt` proves them from the facts of the
  table, and `Section14Concrete.tableAt` proves them at the construction with no further hypothesis.
* `plusDataAt_recOf`, `plusDataAt_recOf_root`: the entry of the data of the expansion is the labelled diagram read at
  the base point, and it vanishes unless the list of the root is the identity.
* `Lemma14_34`, `lemma14_34`: the lemma at every even datum, from the construction at the matrix of every even datum
  (`lemma14_34_of_concrete`, with `partsEvery`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.UnitEquation
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

namespace PlusData

variable (P : PlusData)

/-- **The numbers of the wire of a letter**: the numbers of the family that a label at the start of a run on the
letter names. -/
def wireNumbers (a : Fin P.R.letters) : Set (Fin P.numbers) := {t | ∃ i, P.decodeStart a i = some t}

/-- **The value `Z(D⁺)` of a closed expansion**, in `ℂ`. -/
def plusValue (E : SymPlGH.Evaluation.Odd.Record.Expr P.R.signature [] []) : ℂ :=
  P.ι (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E () ())

variable {P}

/-- **The zero clauses of the table**: at a tuple `t` of numbers where `F(t) ≠ 0`, the numbers at the positions
`(Λ, x)` of every leaf `Λ` are the values of a bijection of the numbers, and the number at the position of every run
on a letter `a` lies in the wire of `a`. -/
theorem F_ne_zero_blocks (ws : WordProgram) (c : CExpr P.R.signature)
    {E : SymPlGH.Evaluation.Odd.Record.Expr P.R.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars P.X ws c = some (⟨[], [], E⟩, ps))
    (t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers) (ht : P.F ws c h t ≠ 0) (j : Fin ps.length) :
    (P.kindAt c j = none →
        Function.Bijective (SymPlGH.Evaluation.Summation.blocksOf (fun j : Fin ps.length => P.width c j) t j)) ∧
      ∀ a, P.kindAt c j = some a → ∀ i,
        SymPlGH.Evaluation.Summation.blocksOf (fun j : Fin ps.length => P.width c j) t j i ∈ P.wireNumbers a := by
  classical
  have hb : blockRecord (fun j : Fin ps.length => P.width c j) (fun j => P.decode c j)
      (marginal (CExpr.selectOf P.X ws h) (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord P.code (P.recOf E))) t ≠
      0 := by
    intro h0
    apply ht
    unfold F
    rw [h0, map_zero]
  obtain ⟨z, hz⟩ : ∃ z, Decodes (fun j : Fin ps.length => P.width c j) (fun j => P.decode c j) z t := by
    by_contra hd
    apply hb
    unfold blockRecord
    rw [dite_eq_right_of_eq_false (eq_false hd)]
  have hj : P.decode c j (z j) =
      some (SymPlGH.Evaluation.Summation.blocksOf (fun j : Fin ps.length => P.width c j) t j) := hz j
  refine ⟨fun hk => ?_, fun a hk i => ?_⟩
  · have hns : ¬ (P.kindAt c j).isSome := by rw [hk]; simp
    unfold decode at hj
    rw [dite_eq_right_of_eq_false (eq_false hns)] at hj
    obtain ⟨u, hu, hut⟩ := Option.map_eq_some_iff.mp hj
    have hbij := P.decodeLeaf_bijective _ u hu
    have hw : P.width c j = P.numbers := by simp [width, hns]
    rw [← hut]
    exact hbij.comp (finCongr hw).bijective
  · have hs : (P.kindAt c j).isSome := by rw [hk]; simp
    unfold decode at hj
    rw [dite_eq_left_of_eq_true (eq_true hs)] at hj
    obtain ⟨u, hu, hut⟩ := Option.map_eq_some_iff.mp hj
    have hget : (P.kindAt c j).get hs = a := by simp [hk]
    have hu' : P.decodeStart a (z j) = some u := by rw [← hget]; exact hu
    rw [← hut]
    exact ⟨z j, hu'⟩

end PlusData

/-! ## The wire of a run at the data of the expansion -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **A number of the wire of a letter of the data of the expansion is a slot of the sort of its typed letter**: the
global number of a slot of the sort of the letter at the lift `1`. -/
theorem plusDecodeStart_slot (b : Fin (plusRD X R ex).letters) (i : Fin (textLabelCount (plusTDatum X R ex)))
    (t : Fin (plusTDatum X R ex).slotWidth) (h : plusDecodeStart X R ex b i = some t) :
    ∃ s : Fin ((plusTDatum X R ex).slots ((plusTDatum X R ex).letterSort (plusLift X R ex b))),
      t = (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort (plusLift X R ex b), s⟩ := by
  unfold plusDecodeStart at h
  split_ifs at h with hi
  exact ⟨_, (Option.some.inj h).symm⟩

/-- **The wire of a letter at the data of the expansion**: its numbers are slots of the sort of the typed letter. -/
theorem plusDataAt_wireNumbers (b : Fin (plusDataAt X R ex).R.letters) (t : Fin (plusDataAt X R ex).numbers)
    (ht : t ∈ (plusDataAt X R ex).wireNumbers b) :
    ∃ s : Fin ((plusTDatum X R ex).slots ((plusTDatum X R ex).letterSort (plusLift X R ex b))),
      t = (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort (plusLift X R ex b), s⟩ := by
  obtain ⟨i, hi⟩ := ht
  exact plusDecodeStart_slot X R ex b i t hi

/-- **The entry of the data of the expansion is the labelled diagram read at the base point**: the record of a closed
expression at labels is its lifted term over the typed datum at the root lift `1`, with the twisted resolutions,
read at the root `m^*(h)` and the character `ζ`. -/
theorem plusDataAt_recOf (E : SymPlGH.Evaluation.Odd.Record.Expr (plusDataAt X R ex).R.signature [] [])
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusDataAt X R ex).lists (plusDataAt X R ex).readers E) :
    (plusDataAt X R ex).recOf E ℓ = plusRecord X R ex E ℓ := rfl

/-- **The record of the data of the expansion vanishes unless the list of the root is the identity.** -/
theorem plusDataAt_recOf_root (E : SymPlGH.Evaluation.Odd.Record.Expr (plusDataAt X R ex).R.signature [] [])
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (plusDataAt X R ex).lists (plusDataAt X R ex).readers E)
    (hroot : SymPlGH.Evaluation.Odd.Record.Expr.top E ℓ ≠ (1 : (plusTDatum X R ex).Perms)) :
    (plusDataAt X R ex).recOf E ℓ = 0 :=
  RecordDatum.readRoot_liftTerm_twisted_eq_zero (plusTDatum X R ex) (plusTD_laws X R ex) (plusTwist_laws X R ex)
    _ _ _ _ _ _ 1 E ℓ hroot

end Route

/-! ## The clauses of the lemma at an outcome -/

/-- **The clauses of Lemma 14.34 at a closed record** `r` with the node `root` of its content, for the kit `K`, the
first `m` fixed scalars, the data `Q` and the catalogue `Cat` of the expansion, an instance of size `g` and the bound
`a (g + 1)^b` on the positions:
* the expansion `D⁺` closes to an expression `E` over the datum, with the coordinates `ps` of its variables;
* the positions, one for each run and one for each leaf and each number of the family, are at most `a (g + 1)^b`;
* the scalar `c₊` is the product of the fixed scalars taken out of `D`, and `c₊ ≠ 0`;
* `Z(D⁺) = Z(D)/c₊` and `Z(D) = c₊ ∑_z F(z)`;
* the entry `F(t)` is `ι` of the record of `E` at the labels that `t` names (`PlusData.F`), and it is zero where the
  labels at a leaf are not the values of a bijection, or the label of a run does not lie in the wire of its
  position. -/
def TableAt (K : RecordKit) (m : ℕ) (Q : PlusData) (Cat : PlusCatalogue Q) (r : Record) (root g a b : ℕ) : Prop :=
  ∃ (E : SymPlGH.Evaluation.Odd.Record.Expr Q.R.signature [] []) (ps : List ℕ)
    (h : CExpr.expandVars Q.X (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 = some (⟨[], [], E⟩, ps)),
    (∑ j : Fin ps.length, Q.width (Record.plus Q Cat K r).2 j) =
      Q.runs (Record.plus Q Cat K r).2 + Q.leaves (Record.plus Q Cat K r).2 * Q.numbers ∧
    Q.runs (Record.plus Q Cat K r).2 + Q.leaves (Record.plus Q Cat K r).2 * Q.numbers ≤ a * (g + 1) ^ b ∧
    r.cplus K m = ∏ c ∈ Finset.range m, K.const c ^ r.scalarExponents c ∧
    r.cplus K m ≠ 0 ∧
    Q.plusValue E = r.closedValue K root / r.cplus K m ∧
    r.closedValue K root = r.cplus K m * ∑ z, Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z ∧
    (∀ t, Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h t =
      Q.ι (blockRecord (fun j : Fin ps.length => Q.width (Record.plus Q Cat K r).2 j)
        (fun j => Q.decode (Record.plus Q Cat K r).2 j)
        (marginal (CExpr.selectOf Q.X (Record.plus Q Cat K r).1 h)
          (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E))) t)) ∧
    ∀ (t : Fin (∑ j : Fin ps.length, Q.width (Record.plus Q Cat K r).2 j) → Fin Q.numbers),
      Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h t ≠ 0 → ∀ j : Fin ps.length,
        (Q.kindAt (Record.plus Q Cat K r).2 j = none →
          Function.Bijective (SymPlGH.Evaluation.Summation.blocksOf
            (fun j : Fin ps.length => Q.width (Record.plus Q Cat K r).2 j) t j)) ∧
        ∀ l, Q.kindAt (Record.plus Q Cat K r).2 j = some l → ∀ i,
          SymPlGH.Evaluation.Summation.blocksOf (fun j : Fin ps.length => Q.width (Record.plus Q Cat K r).2 j) t j i ∈
            Q.wireNumbers l

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **Lemma 14.34 at the pieces of Lemma 14.23 with the facts of the table**: at every outcome of the run with a
closed record, the clauses `TableAt`, with the bound `(2880 (arity + numbers + 1) + 51200 W (k + 20)) (|G| + 1)⁵`. -/
theorem tableAt
    (hv : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
      ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w)))
    (hold : ∀ x r root, (S.run x).outcome = some (r, root) → S.cat.OldWords r.program)
    {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ a, (S.cat.wl a).length ≤ W)
    (hdec : S.plusData.DecodersCover) {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    TableAt S.K S.scalars S.plusData S.cat r root (gsize D x)
      (2880 * (S.plusData.arity + S.plusData.numbers + 1) + 51200 * W * (S.K.arity + 20)) 5 := by
  obtain ⟨E, ps, hE, hw, hb, hc, hsum⟩ := S.table_clause hv hold hW1 hW hdec h
  refine ⟨E, ps, hE, hw, hb, rfl, hc, ?_, hsum, fun _ => rfl, fun t ht j => PlusData.F_ne_zero_blocks _ _ hE t ht j⟩
  rw [hsum, PlusData.sum_F hdec, mul_div_cancel_left₀ _ hc]
  rfl

end Section14Pieces

/-! ## At the construction -/

section Concrete

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **Lemma 14.34 at the construction of Lemma 14.23**: at every outcome of its run with a closed record, the clauses
`TableAt` at the kit, the fixed scalars, the data and the catalogue of the expansion of the construction. -/
theorem Section14Concrete.tableAt (S : Section14Concrete X Cp) :
    ∃ a b : ℕ, ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      TableAt S.pieces.K S.pieces.scalars S.pieces.plusData S.pieces.cat r root (gsize D x) a b := by
  obtain ⟨W, hW1, hW⟩ := plusCatalogue_wl_bound X
  exact ⟨_, 5, fun x r root h => S.pieces.tableAt S.tableValue
    (fun _ r _ _ => plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hW1 hW
    (decodersCover_kit X (routeBlocks X) (routeBanks X)) h⟩

end Concrete

/-! ## The lemma -/

/-- **Lemma 14.34 (Table) at the table of the data of the expansion** (`PlusData.F`, the table `F` of `D⁺` at the
tuple with the number at every start moved by a fixed permutation, `plusF_eq_liftedTable`).
Let `W` have finite type (an even datum of finite raw type with a conjugation with
roots), and let `D` be the closed diagram of an instance (the construction of Lemma 14.23 at an entrance of the route
and a wire system, `Section14Concrete`). With the positions of the expansion `D⁺`, polynomially many in the size of
the input, there are a table `F` on the numbers of the family and a scalar `c₊ ≠ 0` with `Z(D) = c₊ ∑_z F(z)`, as
`TableAt` states at every closed outcome: `c₊` is the product of the fixed scalars taken out of `D`, with
`Z(D⁺) = Z(D)/c₊`; `F(z)` is read on `D⁺` with the labels of `z`; and `F` is zero where the labels at a leaf are not
the values of a bijection, or the label of a run does not lie in the wire of its position, or the list of the root is
not the identity. The record read by `F` is the labelled diagram, the lifted term with the twisted resolutions read at
the root `m^*(h)` and the character `ζ` (`plusRecord`). The run ends without a closed record only when the value is
`0`, and otherwise `Z_W(G,w) = n^q Z(D)`. -/
def Lemma14_34 : Prop :=
  ∀ {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period : ℕ}
    (Cy : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
    Cy.HasFiniteRawType → D.ConjugationRoots →
    ∃ E : EvenRouteEntrance D Cy, letI := E.nonempty; ∃ S : Section14Concrete E.X Cy, ∃ a b : ℕ,
        (∀ x, (S.pieces.run x).outcome = none → value D x = 0) ∧
        (∀ x r root, (S.pieces.run x).outcome = some (r, root) →
          r.IsClosed root ∧ value D x = (q : ℂ) ^ r.q * r.closedValue S.pieces.K root ∧
          TableAt S.pieces.K S.pieces.scalars S.pieces.plusData S.pieces.cat r root (gsize D x) a b) ∧
        ∀ (E' : SymPlGH.Evaluation.Odd.Record.Expr S.pieces.plusData.R.signature [] [])
          (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels S.pieces.plusData.lists S.pieces.plusData.readers E'),
          S.pieces.plusData.recOf E' ℓ =
            plusRecord E.X (routeTyping E.X) (kitExtra E.X (routeBlocks E.X) (routeBanks E.X)) E' ℓ ∧
          (SymPlGH.Evaluation.Odd.Record.Expr.top E' ℓ ≠
              (1 : (plusTDatum E.X (routeTyping E.X) (kitExtra E.X (routeBlocks E.X) (routeBanks E.X))).Perms) →
            S.pieces.plusData.recOf E' ℓ = 0)

/-- **Lemma 14.34 from the construction at the matrix of every even datum.** -/
theorem lemma14_34_of_concrete (h : ConcreteEvery) : Lemma14_34 := by
  intro q P₀ R₀ D period Cy hev hraw hroots
  obtain ⟨E, ⟨W⟩⟩ := exists_routeWireSystem Cy hev hraw hroots
  let _ := E.nonempty
  obtain ⟨S⟩ := h Cy hev hraw hroots E W
  obtain ⟨a, b, hab⟩ := S.tableAt
  obtain ⟨-, h2, h3, -⟩ := S.pieces.run_spec
  refine ⟨E, S, a, b, h2, fun x r root hx => ?_, fun E' ℓ =>
    ⟨rfl, plusDataAt_recOf_root E.X (routeTyping E.X) (kitExtra E.X (routeBlocks E.X) (routeBanks E.X)) E' ℓ⟩⟩
  obtain ⟨-, hcl, -, hval, -⟩ := h3 x r root hx
  exact ⟨hcl, hval, hab x r root hx⟩

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

/-- **Lemma 14.34 (Table) at the table of the data of the expansion** (`Lemma14_34`) at every even datum. -/
theorem lemma14_34 : Lemma14_34 := lemma14_34_of_concrete (concreteEvery_of_parts partsEvery)

end SymPlGH.Paper.Section14Record
