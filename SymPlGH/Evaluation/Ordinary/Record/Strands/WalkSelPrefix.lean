module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QTemplateReads

/-!
# Conditions on the legs of the prefix states along the label references

See Lemmas 17.26 and 17.27.

A condition on the legs of a word, read at the label to the left of each leg and at the resolved label reference of
the leg (`WalkSel`), splits along concatenations (`walkSel_append`). The columns whose nonzero entries satisfy it
(`ColSel`) are carried by an expression from one list of resolved label references to another (`StepSel`) when it is
so for its parts (`stepSel_comp`), and by a layer beside identities when the nonzero entries of the middle expression
satisfy it on their outputs and keep the label to the right of the middle (`stepSel_layer`).

So when every nonzero block of an atom at the label path of the law satisfies the condition on its outputs, from the
label of its left face along the label references of its outputs (`hRole`, `hRead`), the nonzero entries of the
decorated prefix state at the local matrices of an exterior label satisfy it along the label references of its word
(`walkSel_prefix_of_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

section Walk

variable {n : ℕ} {D nC : ℕ} [NeZero D] {Gl : Type} [_root_.Group Gl] {J₀ : Type} [MulAction Gl J₀] (tS : Fin D → Gl)
  (cS : Fin nC → Gl) {dim : Fin n → ℕ} (Sel : ∀ x : Fin n, J₀ → LabVal D nC → Fin (dim x) → Prop)

/-- **A condition on the legs of a word along resolved label references**: every leg satisfies `Sel` at the label to
its left and at its resolved label reference, the labels moving by the steps of the references. -/
def WalkSel : J₀ → List (LabVal D nC) → ∀ w : List (Fin n), WordIdx dim w → Prop
  | _, _, [], _ => True
  | _, [], _ :: _, _ => True
  | l, v :: vs, x :: w, (o, y) => Sel x l v o ∧ WalkSel (labStep tS cS v • l) vs w y

/-- The walk selection holds trivially for the empty reference list, for every word and index. -/
theorem walkSel_nil_refs (l : J₀) : ∀ (w : List (Fin n)) (y : WordIdx dim w), WalkSel tS cS Sel l [] w y
  | [], _ => trivial
  | _ :: _, _ => trivial

/-- **The condition on a concatenation** is the condition on the first word and, from the label after its
references, on the second. -/
theorem walkSel_append : ∀ (u v : List (Fin n)) (l : J₀) (vs : List (LabVal D nC)) (y : WordIdx dim (u ++ v)),
    WalkSel tS cS Sel l vs (u ++ v) y ↔
      WalkSel tS cS Sel l (vs.take u.length) u (appendEquiv dim u v y).1 ∧
        WalkSel tS cS Sel (wiresLabel tS cS l (vs.take u.length)) (vs.drop u.length) v (appendEquiv dim u v y).2
  | [], v, l, vs, y => by
    simp only [List.length_nil, List.take_zero, List.drop_zero]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | x :: u, v, l, [], (o, y) => by
    simp only [List.take_nil, List.drop_nil]
    exact ⟨fun _ => ⟨trivial, walkSel_nil_refs tS cS Sel _ v _⟩, fun _ => trivial⟩
  | x :: u, v, l, w₀ :: vs, (o, y) => by
    rw [appendEquiv_cons_apply]
    simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    show (Sel x l w₀ o ∧ WalkSel tS cS Sel (labStep tS cS w₀ • l) vs (u ++ v) y) ↔
      (Sel x l w₀ o ∧ WalkSel tS cS Sel (labStep tS cS w₀ • l) (vs.take u.length) u (appendEquiv dim u v y).1) ∧ _
    rw [walkSel_append u v _ vs y, and_assoc, wiresLabel_cons]

/-- The walk selection is invariant under equality of words. -/
theorem walkSel_cast {w w' : List (Fin n)} (h : w = w') (l : J₀) (vs : List (LabVal D nC)) (y : WordIdx dim w) :
    WalkSel tS cS Sel l vs w' (cast (congrArg (WordIdx dim) h) y) ↔ WalkSel tS cS Sel l vs w y := by
  subst h; rfl

variable {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K]
  (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (x₀ : J₀)

/-- **The columns whose nonzero entries satisfy the condition** along resolved label references from a label. -/
def ColSel (vs : List (LabVal D nC)) (w : List (Fin n)) (Z : Matrix (WordIdx dim w) Unit K) : Prop :=
  ∀ y, Z y () ≠ 0 → WalkSel tS cS Sel x₀ vs w y

/-- **An expression carries the condition** from one list of resolved label references to another: it sends every
column satisfying it along the first to a column satisfying it along the second. -/
def StepSel (vs vs' : List (LabVal D nC)) {u v : List (Fin n)} (E : PExpr A inp out u v) : Prop :=
  ∀ Z : Matrix (WordIdx dim u) Unit K, ColSel tS cS Sel x₀ vs u Z →
    ColSel tS cS Sel x₀ vs' v (PExpr.value dim M E * Z)

/-- The step selection is preserved by composition: steps from `vs` to `vs'` and from `vs'` to
    `vs''` give the composite from `vs` to `vs''`. -/
theorem stepSel_comp {vs vs' vs'' : List (LabVal D nC)} {u v w : List (Fin n)} {E₁ : PExpr A inp out u v}
    {E₂ : PExpr A inp out v w} (h₁ : StepSel tS cS Sel M x₀ vs vs' E₁) (h₂ : StepSel tS cS Sel M x₀ vs' vs'' E₂) :
    StepSel tS cS Sel M x₀ vs vs'' (.comp E₁ E₂) := by
  intro Z hZ
  show ColSel tS cS Sel x₀ vs'' w (PExpr.value dim M E₂ * PExpr.value dim M E₁ * Z)
  rw [Matrix.mul_assoc]
  exact h₂ _ (h₁ Z hZ)

/-- The step selection is invariant under casting. -/
theorem stepSel_castP {vs vs' : List (LabVal D nC)} {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    {E : PExpr A inp out u v} (h : StepSel tS cS Sel M x₀ vs vs' E) :
    StepSel tS cS Sel M x₀ vs vs' (castP hu hv E) := by
  subst hu; subst hv; exact h

/-- The end of a wire path is the label after following all wires. -/
theorem wiresPath_last_eq (x : J₀) (vs : List (LabVal D nC)) {w : List (Fin n)} (h : vs.length = w.length) :
    (wiresPath tS cS x vs : Path J₀ w) (Fin.last _) = wiresLabel tS cS x vs := by
  rw [wiresPath_apply, Fin.val_last, ← h, List.take_length]

/-- The step selection holds for the identity expression, with the same value list `vs` on both
    sides. -/
theorem stepSel_id (vs : List (LabVal D nC)) (w : List (Fin n)) :
    StepSel tS cS Sel M x₀ vs vs (PExpr.id (A := A) (inp := inp) (out := out) w) := by
  intro Z hZ
  show ColSel tS cS Sel x₀ vs w (1 * Z)
  rw [Matrix.one_mul]
  exact hZ

/-- A nonzero product with a column has a nonzero entry. -/
theorem exists_ne_zero_of_mul_col {u v : List (Fin n)} (X : Matrix (WordIdx dim v) (WordIdx dim u) K)
    (Z : Matrix (WordIdx dim u) Unit K) (y' : WordIdx dim v) (h : (X * Z) y' () ≠ 0) :
    ∃ y, X y' y ≠ 0 ∧ Z y () ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, left_ne_zero_of_mul hy, right_ne_zero_of_mul hy⟩

/-- **An expression whose nonzero entries satisfy the condition on their outputs** carries it to their references. -/
theorem stepSel_of_entries {vs vs' : List (LabVal D nC)} {u v : List (Fin n)} (E : PExpr A inp out u v)
    (h : ∀ yo yi, PExpr.value dim M E yo yi ≠ 0 → WalkSel tS cS Sel x₀ vs' v yo) :
    StepSel tS cS Sel M x₀ vs vs' E := by
  intro Z _ y' hy'
  obtain ⟨y, hy, -⟩ := exists_ne_zero_of_mul_col _ Z y' hy'
  exact h y' y hy

/-- The walk selection entries are invariant under casting. -/
theorem walkSel_entries_castP {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') (E : PExpr A inp out u v)
    (l : J₀) (vs : List (LabVal D nC)) (Q : Prop)
    (h : ∀ yo yi, PExpr.value dim M E yo yi ≠ 0 → WalkSel tS cS Sel l vs v yo ∧ Q) :
    ∀ yo yi, PExpr.value dim M (castP hu hv E) yo yi ≠ 0 → WalkSel tS cS Sel l vs v' yo ∧ Q := by
  subst hu; subst hv; exact h

/-- **A layer beside identities carries the condition** when the nonzero entries of the middle expression satisfy it
on their outputs, from the label left of the middle, and keep the label to the right of the middle. -/
theorem stepSel_layer (Lw Rw : List (Fin n)) {u v : List (Fin n)} (X : PExpr A inp out u v)
    (vsL vin vout vsR : List (LabVal D nC)) (hL : vsL.length = Lw.length) (hin : vin.length = u.length)
    (hout : vout.length = v.length)
    (hX : ∀ yo yi, PExpr.value dim M X yo yi ≠ 0 →
      WalkSel tS cS Sel (wiresLabel tS cS x₀ vsL) vout v yo ∧
        wiresLabel tS cS (wiresLabel tS cS x₀ vsL) vout = wiresLabel tS cS (wiresLabel tS cS x₀ vsL) vin) :
    StepSel tS cS Sel M x₀ (vsL ++ vin ++ vsR) (vsL ++ vout ++ vsR)
      (.tensor (.tensor (.id Lw) X) (.id Rw)) := by
  intro Z hZ y' hy'
  obtain ⟨y, hy, hZy⟩ := exists_ne_zero_of_mul_col _ Z y' hy'
  have hW := hZ y hZy
  simp only [PExpr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] at hy
  have hR : (appendEquiv dim (Lw ++ v) Rw y').2 = (appendEquiv dim (Lw ++ u) Rw y).2 := by
    by_contra hne; simp only [hne, ↓reduceIte, mul_zero] at hy; exact hy rfl
  simp only [hR, ↓reduceIte, mul_one] at hy
  have hLe : (appendEquiv dim Lw v (appendEquiv dim (Lw ++ v) Rw y').1).1 =
      (appendEquiv dim Lw u (appendEquiv dim (Lw ++ u) Rw y).1).1 := by
    by_contra hne; simp only [hne, ↓reduceIte, zero_mul] at hy; exact hy rfl
  simp only [hLe, ↓reduceIte, one_mul] at hy
  have hl1 : (vsL ++ vin).length = (Lw ++ u).length := by simp [hL, hin]
  have hl2 : (vsL ++ vout).length = (Lw ++ v).length := by simp [hL, hout]
  rw [walkSel_append tS cS Sel (Lw ++ u) Rw, ← hl1, List.take_left, List.drop_left,
    walkSel_append tS cS Sel Lw u, ← hL, List.take_left, List.drop_left] at hW
  rw [walkSel_append tS cS Sel (Lw ++ v) Rw, ← hl2, List.take_left, List.drop_left,
    walkSel_append tS cS Sel Lw v, ← hL, List.take_left, List.drop_left, hLe, hR]
  obtain ⟨hmid, hlab⟩ := hX _ _ hy
  refine ⟨⟨hW.1.1, hmid⟩, ?_⟩
  rw [wiresLabel_append, hlab, ← wiresLabel_append]
  exact hW.2

end Walk

/-! ## The decorated prefix states -/

section Prefix

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {dim : Fin T.letters → ℕ} {K : Type} [CommRing K] (zz : List (Fin d) × List (Fin d))
  (B : ∀ a : RefAtom (withReaders T.signature), Path J₀ ((withReaders T.signature).input a.1) →
    Path J₀ ((withReaders T.signature).output a.1) →
    Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1)) K)
  (hsupp : ∀ a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf zz a p ≠ some q → B a p q = 0)
  (x₀ : J₀) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (cfg : ConfigRule N W)
  (Sel : ∀ x : Fin T.letters, J₀ → LabVal d (1 + 2 * N) → Fin (dim x) → Prop)

/-- The nonzero blocks of the coupon of a role at the label path of the law satisfy the condition on their outputs,
from the label of its left face along the label references of its outputs. -/
def RoleSel : Prop :=
  ∀ (k : CompiledRole N W) (refs : TagRefs) p q j i,
    fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q →
    B (Fin.castAdd T.letters (ρ.coupon k), refs) p q j i ≠ 0 →
    WalkSel (tagSteps tagTr) (codeTrOf lineR) Sel (p 0) ((outLabs ρ.words k refs).map (refLab zz))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))) j

/-- The nonzero blocks of the reader of a sort letter at the label path of the law satisfy the condition on their
output, from the label of its left face at the label reference of its own tag. -/
def ReadSel : Prop :=
  ∀ (b : CompiledLetter N) (t : ℕ) p q j i, IsSortT ρ (ρ.letter b) →
    fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (Fin.natAdd T.signature.coupons (ρ.letter b), readerRefs t) p =
      some q →
    B (Fin.natAdd T.signature.coupons (ρ.letter b), readerRefs t) p q j i ≠ 0 →
    WalkSel (tagSteps tagTr) (codeTrOf lineR) Sel (p 0) [refLab zz (tagLab (false, t) : LabRef (1 + 2 * N))]
      ((withReaders T.signature).output (Fin.natAdd T.signature.coupons (ρ.letter b))) j

set_option hygiene false in
local notation "QM" => (qRefMat ρ roleOf tagTr lineR zz B hsupp x₀)

set_option hygiene false in
local notation "SS" => (StepSel (tagSteps tagTr) (codeTrOf lineR) Sel QM x₀)

/-- The step selection of a decorated expression carries over to the decorated cast expression. -/
theorem stepSel_decorateL_castExpr (f fr : ℕ → TagRefsL (1 + 2 * N)) {vs vs' : List (LabVal d (1 + 2 * N))}
    {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v') (e : Expr T.signature u v) (i t : ℕ)
    (h : SS vs vs' (decorateL f fr e i t)) : SS vs vs' (decorateL f fr (castExpr hu hv e) i t) := by
  subst hu; subst hv; exact h

/-- If the local matrix at a path has a nonzero entry, the fibre law at that path gives some `q`
    with a nonzero `B` entry. -/
theorem locAtPath_ne_zero {a : RefAtomL (withReaders T.signature) (1 + 2 * N)}
    {p : Path J₀ ((withReaders T.signature).input a.1)} {j i}
    (h : locAtPath (qFibreTablesL ρ roleOf tagTr lineR zz B hsupp) a p j i ≠ 0) :
    ∃ q, fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (forgetL a) p = some q ∧ B (forgetL a) p q j i ≠ 0 := by
  unfold locAtPath at h
  revert h
  show ∀ _ : (match fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (forgetL a) p with
      | some q => (if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then B (forgetL a) p q else 0)
      | none => 0) j i ≠ 0, _
  cases hl : fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (forgetL a) p with
  | none => intro h; exact absurd rfl h
  | some q =>
    intro h
    refine ⟨q, rfl, fun h0 => h ?_⟩
    dsimp only
    split_ifs
    · exact h0
    · rfl

include hinj in
/-- **The layer of a role carries the condition** from the label references of its word to those in which the label
references of its inputs are replaced by those of its outputs. -/
theorem stepSel_layer_role (hR : RoleSel ρ roleOf tagTr lineR zz B Sel) (k : CompiledRole N W) (pos : ℕ)
    (w : List (CompiledLetter N)) (hfit : (⟨pos, .role k⟩ : Layer N W).Fits w) (ls : List (LabRef (1 + 2 * N)))
    (hls : ls.length = w.length) (refs : TagRefs) (f fr : ℕ → TagRefsL (1 + 2 * N)) (i t' : ℕ)
    (hf : f i = (refs, ls.take pos, (ls.drop pos).take k.input.length)) :
    SS (ls.map (refLab zz))
      ((ls.take pos ++ outLabs ρ.words k refs ++ ls.drop (pos + k.input.length)).map (refLab zz))
      (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
        (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) i t') := by
  have hpos : pos + k.input.length ≤ ls.length := hls ▸ hfit.1
  have hsplit : ls.map (refLab zz) = (ls.take pos).map (refLab zz) ++ ((ls.drop pos).take k.input.length).map
      (refLab zz) ++ (ls.drop (pos + k.input.length)).map (refLab zz) := by
    rw [← List.map_append, ← List.map_append, List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  rw [hsplit, List.map_append, List.map_append, decorateL_castExpr]
  refine stepSel_castP _ _ _ _ _ _ _ ?_
  unfold layerExpr
  rw [decorateL_castExpr]
  refine stepSel_castP _ _ _ _ _ _ _ ?_
  have hin : ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length = k.input.length := by
    rw [withReaders_input_coupon, ρ.input_eq, List.length_map]
  refine stepSel_layer _ _ _ QM x₀ _ _ _ _ _ _ _ (by simp; omega) (by simp [LayerOp.input]; omega)
    (by simp [outLabs_length, LayerOp.output]) ?_
  show ∀ yo yi, PExpr.value dim QM (decorateL f fr (castExpr (ρ.input_eq k) (ρ.output_eq k)
    (Expr.coupon (ρ.coupon k))) i t') yo yi ≠ 0 → _
  rw [decorateL_castExpr]
  refine walkSel_entries_castP _ _ _ QM _ _ _ _ _ _ ?_
  refine walkSel_entries_castP _ _ _ QM _ _ _ _ _ _ ?_
  intro yo yi hy
  have hy' : locAtPath (qFibreTablesL ρ roleOf tagTr lineR zz B hsupp) (Fin.castAdd T.letters (ρ.coupon k), f i)
      (wiresPath (tagSteps tagTr) (codeTrOf lineR)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ ((f i).2.1.map (refLab zz))) ((f i).2.2.map (refLab zz)))
      yo yi ≠ 0 := hy
  obtain ⟨q, hq, hB⟩ := locAtPath_ne_zero ρ roleOf tagTr lineR zz B hsupp hy'
  rw [hf] at hq hB
  have hq' := fibreLawP_out_role ρ roleOf lineR (tagSteps tagTr) hinj zz k refs _ _ q rfl hq
  have hends := fibreLawP_keeps_ends lineR (tagSteps tagTr) ρ roleOf zz _ _ _ hq
  refine ⟨hR k refs _ q yo yi hq hB, ?_⟩
  have ho : ((outLabs ρ.words k refs).map (refLab zz)).length =
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length := by
    rw [withReaders_output_coupon, ρ.output_eq, List.length_map, List.length_map, outLabs_length]
  have hi : (((ls.drop pos).take k.input.length).map (refLab zz)).length =
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length := by
    rw [hin, List.length_map, List.length_take, List.length_drop]; omega
  have e2 := hends.2
  rw [hq'] at e2
  exact (wiresPath_last_eq (tagSteps tagTr) (codeTrOf lineR) _ _ ho).symm.trans
    (e2.trans (wiresPath_last_eq (tagSteps tagTr) (codeTrOf lineR) _ _ hi))

/-- **The layer of a reader of a sort letter carries the condition** from the label references of its word to those
in which the label reference of its wire is its own tag. -/
theorem stepSel_layer_read (hR : ReadSel ρ roleOf tagTr lineR zz B Sel) (b : CompiledLetter N)
    (hb : IsSortT ρ (ρ.letter b)) (pos : ℕ) (w : List (CompiledLetter N))
    (hfit : (⟨pos, .read b⟩ : Layer N W).Fits w) (ls : List (LabRef (1 + 2 * N))) (hls : ls.length = w.length)
    (f fr : ℕ → TagRefsL (1 + 2 * N)) (i t' r₀ : ℕ)
    (hfr : fr t' = (readerRefs r₀, ls.take pos, (ls.drop pos).take 1)) :
    SS (ls.map (refLab zz)) ((ls.set pos (tagLab (false, r₀))).map (refLab zz))
      (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read b⟩ w hfit)) rfl
        (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)) (.read b))) i t') := by
  have hpos : pos + 1 ≤ ls.length := hls ▸ hfit.1
  have hsplit : ls.map (refLab zz) = (ls.take pos).map (refLab zz) ++ ((ls.drop pos).take 1).map
      (refLab zz) ++ (ls.drop (pos + 1)).map (refLab zz) := by
    rw [← List.map_append, ← List.map_append, List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  have hset : (ls.set pos (tagLab (false, r₀))).map (refLab zz) = (ls.take pos).map (refLab zz) ++
      [refLab zz (tagLab (false, r₀) : LabRef (1 + 2 * N))] ++ (ls.drop (pos + 1)).map (refLab zz) := by
    simp [List.set_eq_take_append_cons_drop, show pos < ls.length by omega]
  rw [hsplit, hset, decorateL_castExpr]
  refine stepSel_castP _ _ _ _ _ _ _ ?_
  unfold layerExpr
  rw [decorateL_castExpr]
  refine stepSel_castP _ _ _ _ _ _ _ ?_
  refine stepSel_layer _ _ _ QM x₀ _ _ _ _ _ _ _ (by simp; omega) (by simp [LayerOp.input]; omega) rfl ?_
  show ∀ yo yi, PExpr.value dim QM (decorateL f fr (Expr.read (ρ.letter b)) i t') yo yi ≠ 0 → _
  refine walkSel_entries_castP _ _ _ QM _ _ _ _ _ _ ?_
  intro yo yi hy
  have hy' : locAtPath (qFibreTablesL ρ roleOf tagTr lineR zz B hsupp)
      (Fin.natAdd T.signature.coupons (ρ.letter b), fr t')
      (wiresPath (tagSteps tagTr) (codeTrOf lineR)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ ((fr t').2.1.map (refLab zz))) ((fr t').2.2.map (refLab zz)))
      yo yi ≠ 0 := hy
  obtain ⟨q, hq, hB⟩ := locAtPath_ne_zero ρ roleOf tagTr lineR zz B hsupp hy'
  rw [hfr] at hq hB
  have hq' := fibreLawP_out_reader ρ roleOf lineR (tagSteps tagTr) zz (ρ.letter b) hb r₀ _ _ q rfl hq
  have hends := fibreLawP_keeps_ends lineR (tagSteps tagTr) ρ roleOf zz _ _ _ hq
  refine ⟨hR b r₀ _ q yo yi hb hq hB, ?_⟩
  have ho : [refLab zz (tagLab (false, r₀) : LabRef (1 + 2 * N))].length =
      ((withReaders T.signature).output (Fin.natAdd T.signature.coupons (ρ.letter b))).length := by
    rw [withReaders_output_reader]; rfl
  have hi : (((ls.drop pos).take 1).map (refLab zz)).length =
      ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter b))).length := by
    rw [withReaders_input_reader, List.length_map, List.length_take, List.length_drop]; simp; omega
  have e2 := hends.2
  rw [hq'] at e2
  exact (wiresPath_last_eq (tagSteps tagTr) (codeTrOf lineR) _ _ ho).symm.trans
    (e2.trans (wiresPath_last_eq (tagSteps tagTr) (codeTrOf lineR) _ _ hi))

include hinj in
/-- **The layers carry the condition** from the label references of the word before them to those after them, when
the decorations agree with the labelled references of the layers on their ranges. -/
theorem stepSel_decorateL_foldl (hR : RoleSel ρ roleOf tagTr lineR zz B Sel)
    (hRd : ReadSel ρ roleOf tagTr lineR zz B Sel)
    (f fr : ℕ → TagRefsL (1 + 2 * N)) (dflt : TagRefsL (1 + 2 * N)) (w₀ : List (CompiledLetter N))
    (vs₀ : List (LabVal d (1 + 2 * N))) :
    ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
      (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
      (w' : List (CompiledLetter N))
      (e' : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter))
      (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (i t' : ℕ),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      (∀ j, j < (layerRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).length →
        f (i + couponCount e + j) = (layerRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).getD j dflt) →
      (∀ j, j < (layerReaderRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).length →
        fr (t' + tagCount e + j) = (layerReaderRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).getD j dflt) →
      (∀ ℓ ∈ Ls, ∀ b, ℓ.op = .read b → IsSortT ρ (ρ.letter b)) →
      ls.length = w.length →
      SS vs₀ (ls.map (refLab zz)) (decorateL f fr e i t') →
      SS vs₀ ((layersStateSL ρ cfg Ls w rs ls (t' + tagCount e)).2.2.1.map (refLab zz)) (decorateL f fr e' i t')
  | [], w, e, w', e', rs, ls, i, t', h, _, _, _, _, hst => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    exact hst
  | ℓ :: Ls, w, e, w', e', rs, ls, i, t', h, hf, hfr, hsort, hls, hst => by
    simp only [List.foldl_cons] at h
    by_cases hfit : ℓ.Fits w
    swap
    · have hstep : buildStep ρ w₀ (some ⟨w, e⟩) ℓ = none := by simp [buildStep, hfit]
      rw [hstep] at h
      have : Ls.foldl (buildStep ρ w₀) none = none := by
        clear h hf hfr hsort hst; induction Ls with
        | nil => rfl
        | cons x Ls ih => simpa [buildStep] using ih
      rw [this] at h
      exact absurd h (by simp)
    simp only [buildStep, hfit, ↓reduceDIte] at h
    obtain ⟨pos, op⟩ := ℓ
    cases op with
    | read b =>
      have hcX : couponCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read b⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)) (.read b))) = 0 :=
        (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.read b))
      have htX : tagCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read b⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)) (.read b))) = 1 :=
        (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.read b))
      have hsame : Layer.apply ρ.words ⟨pos, .read b⟩ w = w := by
        have hsplit := Layer.split_of_fits ⟨pos, .read b⟩ w hfit
        simpa [Layer.apply, LayerOp.output, LayerOp.input] using hsplit
      have hb := hsort _ List.mem_cons_self b rfl
      have h0 := hfr 0 (by simp [layerReaderRefsSL])
      simp only [add_zero, layerReaderRefsSL, List.getD_cons_zero] at h0
      have hL := stepSel_layer_read ρ roleOf tagTr lineR zz B hsupp x₀ Sel hRd b hb pos w hfit ls hls f fr
        (i + couponCount e) (t' + tagCount e) (t' + tagCount e) h0
      have e2 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter), tagCount X = 1 →
          t' + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t' + tagCount e + 1 := by
        intro X hX; simp only [tagCount, hX]; omega
      have e1 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter), couponCount X = 0 →
          couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e := by
        intro X hX; simp only [couponCount, hX, add_zero]
      have hRefs : ∀ rs' ls' t₁, layerRefsSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layerRefsSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hRRefs : ∀ rs' ls' t₁, layerReaderRefsSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layerReaderRefsSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hSt : ∀ rs' ls' t₁, layersStateSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layersStateSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hrec := stepSel_decorateL_foldl hR hRd f fr dflt w₀ vs₀ Ls _ _ w' e' (rs.set pos (false, t' + tagCount e))
        (ls.set pos (tagLab (false, t' + tagCount e))) i t' h
        (fun j hj => by
          rw [e2 _ htX, hRefs] at hj
          rw [e1 _ hcX, e2 _ htX, hRefs]
          exact hf j (by simpa [layerRefsSL] using hj))
        (fun j hj => by
          rw [e2 _ htX, hRRefs] at hj
          rw [e2 _ htX, hRRefs, show t' + tagCount e + 1 + j = t' + tagCount e + (j + 1) by omega]
          exact hfr (j + 1) (by simp [layerReaderRefsSL]; omega))
        (fun ℓ' hℓ' b' hb' => hsort ℓ' (List.mem_cons_of_mem _ hℓ') b' hb')
        (by rw [List.length_set, hsame]; exact hls) (stepSel_comp _ _ _ _ _ hst hL)
      rw [e2 _ htX, hSt] at hrec
      exact hrec
    | role k =>
      have hcX : couponCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) = 1 :=
        (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.role k))
      have htX : tagCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) = 0 :=
        (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.role k))
      have h0 := hf 0 (by simp [layerRefsSL])
      simp only [add_zero, layerRefsSL, List.getD_cons_zero] at h0
      have hL := stepSel_layer_role ρ roleOf tagTr lineR zz B hsupp x₀ hinj Sel hR k pos w hfit ls hls
        (cfg.refs k (inRefs pos k.input.length rs) (t' + tagCount e)) f fr (i + couponCount e) (t' + tagCount e) h0
      have e1 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter), couponCount X = 1 →
          couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e + 1 := by
        intro X hX; simp only [couponCount, hX]
      have e2 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter), tagCount X = 0 →
          t' + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t' + tagCount e := by
        intro X hX; simp only [tagCount, hX, add_zero]
      have hlen : (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) (t' + tagCount e)) ++
          ls.drop (pos + k.input.length)).length = (Layer.apply ρ.words ⟨pos, .role k⟩ w).length := by
        have hp := hfit.1
        simp only [LayerOp.input] at hp
        simp only [Layer.apply, LayerOp.output, LayerOp.input, List.length_append, List.length_take, List.length_drop,
          outLabs_length, hls]
      have hrec := stepSel_decorateL_foldl hR hRd f fr dflt w₀ vs₀ Ls _ _ w' e'
        (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) (t' + tagCount e) ++ rs.drop (pos + k.input.length))
        (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) (t' + tagCount e)) ++
          ls.drop (pos + k.input.length)) i t' h
        (fun j hj => by
          rw [e2 _ htX] at hj
          rw [e1 _ hcX, e2 _ htX, show i + (couponCount e + 1) + j = i + couponCount e + (j + 1) by omega]
          exact hf (j + 1) (by simp only [layerRefsSL, List.length_cons]; omega))
        (fun j hj => by
          rw [e2 _ htX] at hj
          rw [e2 _ htX]
          exact hfr j (by simpa [layerReaderRefsSL] using hj))
        (fun ℓ' hℓ' b' hb' => hsort ℓ' (List.mem_cons_of_mem _ hℓ') b' hb') hlen (stepSel_comp _ _ _ _ _ hst hL)
      rw [e2 _ htX] at hrec
      exact hrec

include hinj in
/-- **The nonzero entries of the decorated prefix state at the local matrices of an exterior label satisfy the
condition along the label references of its word**, when the nonzero blocks of the atoms at the label paths of the law
satisfy it on their outputs (`RoleSel`, `ReadSel`). -/
theorem walkSel_prefix_of_value (hR : RoleSel ρ roleOf tagTr lineR zz B Sel)
    (hRd : ReadSel ρ roleOf tagTr lineR zz B Sel) (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (y : WordIdx dim (w.map ρ.letter))
    (h : PExpr.value dim QM
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) y () ≠ 0) :
    WalkSel (tagSteps tagTr) (codeTrOf lineR) Sel x₀
      ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
        [codeLab unitTrCode] 0).2.2.1.map (refLab zz)) (w.map ρ.letter) y := by
  have hall : groups.flatMap (Group.layers ρ.words) =
      (groups.take j).flatMap (Group.layers ρ.words) ++ (groups.drop j).flatMap (Group.layers ρ.words) := by
    rw [← List.flatMap_append, List.take_append_drop]
  set f := compiledRefsL ρ cfg groups with hfdef
  set fr := compiledReaderRefsL ρ cfg groups with hfrdef
  have hroot : SS [] ([codeLab unitTrCode].map (refLab zz)) (decorateL f fr (rootExpr ρ) 0 0) := by
    unfold rootExpr
    refine stepSel_decorateL_castExpr ρ roleOf tagTr lineR zz B hsupp x₀ Sel f fr _ _ _ 0 0 ?_
    refine stepSel_of_entries _ _ _ _ _ _ fun yo yi hy => ?_
    have H := walkSel_entries_castP (tagSteps tagTr) (codeTrOf lineR) Sel QM
      (withReaders_input_coupon T.signature (ρ.coupon .root)) (withReaders_output_coupon T.signature (ρ.coupon .root))
      (PExpr.atom (Fin.castAdd T.letters (ρ.coupon .root), f 0) : RefExprL (withReaders T.signature) (1 + 2 * N) _ _)
      x₀ ([codeLab unitTrCode].map (refLab zz)) True (fun yo yi hy => by
        have hy' : locAtPath (qFibreTablesL ρ roleOf tagTr lineR zz B hsupp)
            (Fin.castAdd T.letters (ρ.coupon .root), f 0)
            (wiresPath (tagSteps tagTr) (codeTrOf lineR)
              (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ ((f 0).2.1.map (refLab zz)))
              ((f 0).2.2.map (refLab zz))) yo yi ≠ 0 := hy
        obtain ⟨q, hq, hB⟩ := locAtPath_ne_zero ρ roleOf tagTr lineR zz B hsupp hy'
        exact ⟨hR .root (f 0).1 _ q yo yi hq hB, trivial⟩) yo yi hy
    exact H.1
  have hfold := stepSel_decorateL_foldl ρ roleOf tagTr lineR zz B hsupp x₀ hinj cfg Sel hR hRd f fr (rootRefsL cfg)
    [.even] ([codeLab unitTrCode].map (refLab zz))
    ((groups.take j).flatMap (Group.layers ρ.words)) [.even] (Expr.id _) w e [(false, 0)] [codeLab unitTrCode]
    (0 + 1) (0 + 0) hb
    (fun j' hj' => by
      rw [hfdef]
      simp only [couponCount, tagCount, compiledRefsL] at hj' ⊢
      rw [show 0 + 1 + 0 + j' = j' + 1 by omega, List.getD_cons_succ, hall, layerRefsSL_append,
        getD_append_left' _ _ _ hj'])
    (fun j' hj' => by
      rw [hfrdef]
      simp only [tagCount, compiledReaderRefsL] at hj' ⊢
      rw [show 0 + 0 + 0 + j' = j' by omega, hall, layerReaderRefsSL_append, getD_append_left' _ _ _ hj'])
    (fun ℓ hℓ b hb' => layers_read_isSortT ρ groups ℓ (by rw [hall]; exact List.mem_append_left _ hℓ) b hb')
    rfl (stepSel_id _ _ _ _ _ _ _)
  simp only [tagCount, add_zero] at hfold
  have hroot1 : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have hrootT : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  have hall' : SS [] ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
      [codeLab unitTrCode] 0).2.2.1.map (refLab zz)) (decorateL f fr (prefixExpr ρ e) 0 0) := by
    show SS [] _ (PExpr.comp (decorateL f fr (rootExpr ρ) 0 0) (decorateL f fr (castExpr (output_root_eq ρ) rfl e)
      (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ))))
    rw [hroot1, hrootT]
    exact stepSel_comp _ _ _ _ _ hroot
      (stepSel_decorateL_castExpr ρ roleOf tagTr lineR zz B hsupp x₀ Sel f fr _ _ e _ _ hfold)
  have hZ := hall' (1 : Matrix (WordIdx dim ([] : List (Fin T.letters))) Unit K) (fun _ _ => trivial) y
  rw [Matrix.mul_one] at hZ
  exact hZ h

end Prefix

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
