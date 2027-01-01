module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledEntry
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRecord
public import SymPlGH.Evaluation.Ordinary.Record.WitnessFit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ChartCompress

/-!
# The record identity of the labelled template through the frames

For a complete assignment one exterior fibre label is fixed and labels are propagated through the planar dual
graph, with homogeneous matrix units and the same frames on the two ends of a matched wire
(Lemma 17.27). The labelled template of the compiled expression, read at a tuple of tags with the
cells at the exterior label
`x₀`, is the record at that tuple (`tupleRecord_eq_compiledTemplateSL_frames`):
* by `compiledTemplateSL_eq_lvalB` it is the labelled evaluation at `x₀` of the strand matrices `compiledMLP` of the
  atoms of the compiled expression with labelled references;
* the relation (E) between these matrices and a family of blocks, at every pair of label paths with common end
  labels, carries this labelled evaluation to the labelled evaluation of the blocks (`lvalB_frame_closed`), which is
  the record when the blocks have the record as their labelled value at `x₀` (`hval`).

With the labelled relation of the frames the blocks are the fibre blocks of the maps with code legs at the tags
(`tupleRecord_eq_compiledTemplateSL_relL`). The fibre record identity of a family of label blocks of the atoms is the
identity `hval` for its fibre blocks on the compiled expression with references; for the fibres of generated maps it
is the physical value identity (`hrecF_of_hrec`, through `lvalB_fibre_closed`). The physical value identity holds
when the generated maps are the tables in the coordinates of the alphabet of the fibre (`hrec_of_tables`, through
`value_decorate_closed`), and when they are the tables compressed by isometric charts of the letters, every table
mapping the chart range of its input word into that of its output word (`hrec_of_charts`, through
`value_compress_closed`; Lemma 17.27: a field line has one homogeneous coordinate, the range of its state).
Forgetting the label references of the compiled expression keeps its atoms (`atoms_compiledRefExpr`, through
`atoms_decorateL_forget`, `compiledRefsL_fst` and `compiledReaderRefsL_fst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Forgetting the label references of a decorated expression -/

section Forget

variable {n : ℕ} {S : CouponSignature n} {nC : ℕ} (f fr : ℕ → TagRefsL nC) {dim : Fin n → ℕ} {K : Type}
  [CommRing K]
  (M : ∀ a : RefAtom (withReaders S),
    Matrix (WordIdx dim ((withReaders S).output a.1)) (WordIdx dim ((withReaders S).input a.1)) K)

/-- **The atoms of an expression with labelled references forget to the atoms of the expression with the forgotten
references**, when every reader carries the references of its own tag. -/
theorem atoms_decorateL_forget :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (i t : ℕ),
      (∀ j < tagCount e, (fr (t + j)).1 = Ribbon.readerRefs (t + j)) →
      (PExpr.atoms (decorateL f fr e i t)).map forgetL = PExpr.atoms (decorate (fun j => (f j).1) e i t)
  | _, _, .coupon k, i, t, _ => by
    simp only [decorateL, decorate, atoms_castP, PExpr.atoms, List.map_cons, List.map_nil, forgetL]
  | _, _, .id w, _, _, _ => rfl
  | _, _, .read a, i, t, h => by
    have h0 := h 0 (by simp [tagCount])
    simp only [add_zero] at h0
    simp only [decorateL, decorate, atoms_castP, PExpr.atoms, List.map_cons, List.map_nil, forgetL, h0]
  | _, _, .comp e₁ e₂, i, t, h => by
    simp only [decorateL, decorate, PExpr.atoms, List.map_append]
    rw [atoms_decorateL_forget e₁ i t (fun j hj => h j (by simp only [tagCount]; omega)),
      atoms_decorateL_forget e₂ (i + couponCount e₁) (t + tagCount e₁) (fun j hj => by
        rw [show t + tagCount e₁ + j = t + (tagCount e₁ + j) by omega]
        exact h _ (by simp only [tagCount]; omega))]
  | _, _, .tensor e₁ e₂, i, t, h => by
    simp only [decorateL, decorate, PExpr.atoms, List.map_append]
    rw [atoms_decorateL_forget e₁ i t (fun j hj => h j (by simp only [tagCount]; omega)),
      atoms_decorateL_forget e₂ (i + couponCount e₁) (t + tagCount e₁) (fun j hj => by
        rw [show t + tagCount e₁ + j = t + (tagCount e₁ + j) by omega]
        exact h _ (by simp only [tagCount]; omega))]

end Forget

namespace Ribbon

/-! ## The forgotten references of the compiled expression -/

section Refs

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- Forgetting the labels of the labelled layer references. -/
theorem layerRefsSL_fst : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
    (layerRefsSL ρ cfg Ls w rs ls t).map Prod.fst = layerRefsS ρ cfg Ls w rs t
  | [], _, _, _, _ => rfl
  | ⟨pos, .read a⟩ :: rest, w, rs, ls, t => by
    simp only [layerRefsSL, layerRefsS]
    exact layerRefsSL_fst rest _ _ _ _
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t => by
    simp only [layerRefsSL, layerRefsS, List.map_cons]
    rw [layerRefsSL_fst rest]

/-- **The labelled references of the coupons forget to their references.** -/
theorem compiledRefsL_fst (groups : List (Group N W)) (i : ℕ) :
    (compiledRefsL ρ cfg groups i).1 = compiledRefs ρ cfg groups i := by
  unfold compiledRefsL compiledRefs
  rw [← layerRefsSL_fst ρ cfg _ _ _ [codeLab unitTrCode] 0]
  have h := List.getD_map (rootRefsL cfg :: layerRefsSL ρ cfg (groups.flatMap (Group.layers ρ.words))
    [.even] [(false, 0)] [codeLab unitTrCode] 0) (rootRefsL cfg) Prod.fst (n := i)
  rw [List.map_cons] at h
  exact h.symm

/-- Forgetting the labels of the labelled reader references. -/
theorem layerReaderRefsSL_fst : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
    (layerReaderRefsSL ρ cfg Ls w rs ls t).map Prod.fst = (List.range (readCount Ls)).map fun j => readerRefs (t + j)
  | [], _, _, _, _ => rfl
  | ⟨pos, .read a⟩ :: rest, w, rs, ls, t => by
    simp only [layerReaderRefsSL, readCount, List.map_cons]
    rw [layerReaderRefsSL_fst rest, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, add_zero]
    congr 1
    exact List.map_congr_left fun j _ => by simp only [Function.comp_apply]; congr 1; omega
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t => by
    simp only [layerReaderRefsSL, readCount]
    exact layerReaderRefsSL_fst rest _ _ _ _

/-- **Every reader of the compiled expression carries the references of its own tag.** -/
theorem compiledReaderRefsL_fst (groups : List (Group N W)) (t : ℕ)
    (ht : t < readCount (groups.flatMap (Group.layers ρ.words))) :
    (compiledReaderRefsL ρ cfg groups t).1 = readerRefs t := by
  unfold compiledReaderRefsL
  have hmap := layerReaderRefsSL_fst ρ cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
    [codeLab unitTrCode] 0
  set l := layerReaderRefsSL ρ cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)] [codeLab unitTrCode] 0
  have h2 : (l[t]?).map Prod.fst = some (readerRefs t) := by
    rw [← List.getElem?_map, hmap]
    simp [ht]
  rw [List.getD_eq_getElem?_getD]
  cases h : l[t]? with
  | none => simp [h] at h2
  | some x =>
    simp only [h, Option.map_some, Option.some.injEq] at h2
    simpa using h2

/-- **The atoms of the compiled expression with references are its atoms**, when the layers run from `[A]` to the
empty word. -/
theorem atoms_compiledRefExpr (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) :
    PExpr.atoms (compiledRefExpr ρ cfg groups) = compiledAtomsS ρ cfg groups := by
  have hreads : ∀ j < tagCount (compiledExpr ρ groups), (compiledReaderRefsL ρ cfg groups (0 + j)).1 =
      readerRefs (0 + j) := fun j hj => by
    rw [Nat.zero_add]
    exact compiledReaderRefsL_fst ρ cfg groups j (by rw [← tagCount_compiledExpr ρ groups hfit]; exact hj)
  have h := atoms_decorateL_forget (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
    (compiledExpr ρ groups) 0 0 hreads
  rw [show (fun j => (compiledRefsL ρ cfg groups j).1) = compiledRefs ρ cfg groups from
    funext fun j => compiledRefsL_fst ρ cfg groups j] at h
  rw [← compiledAtomsSL_forget ρ cfg groups, ← atoms_compiledRefExprL ρ cfg groups hfit]
  exact h.symm

end Refs

/-! ## The record identity -/

section Record

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (cfg : ConfigRule N W)
  (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  {Lt : Type} {F : Alphabet Lt} {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)

end Record

/-! ## Through the labelled relation of the frames -/

section Rel

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (cfg : ConfigRule N W)
  (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin T.letters → ι) (e : Fin d ≃ Fin Dp)

end Rel

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
