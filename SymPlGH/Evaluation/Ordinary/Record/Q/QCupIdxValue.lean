module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCupCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupRelValueW
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The signed relaxed cups at the sector read off a code

Lemma 17.27 (the cup of `A` is the coproduct of a unit), Section 17 (Clifford summands: the sector `ε` of the tag of a
coordinate of `A` at its labels), Lemma 17.27.

The cup of a letter at the sector `g` is the signed relaxed cup on the coordinates of the letter leg of sector `g` and
zero elsewhere (`qRelCupε_apply`). With the blocks of the indexed coupons those of the coupons, the local matrix of a
coded coupon at any index is its local matrix (`qMatUE_coupon`), and the local matrix of the cup or cap of a letter at
the sector read off its configuration and outer labels is its local matrix with the cups at that sector
(`qMatUE_cupIdx`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.Complexity SymPlGH.Complexity.Structured

section CupsAt

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) [NeZero T.letters]
  {J₀ : Type} {sd : ℕ} [NeZero sd] {s : Fin T.letters → ℕ}
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (μ : Fin T.letters → ℕ) {dQ : Fin T.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd) {K : Type} [Field K]

open Classical in
/-- **The cup of a letter at the sector `g` is the signed relaxed cup on the coordinates of the letter leg of sector
`g`**, zero on the others. -/
theorem qRelCupε_apply (rdS : ∀ y, Fin (sd ^ s y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
    (x : CompiledLetter N) (l m : J₀) (g : Fin 2)
    (j : WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (i : WordIdx dQ ([] : List (Fin T.letters))) :
    qRelCupε ρ hsd μ spS crd (K := K) rdS εS x l m g j i =
      if εS (ρ.letter x) m l (spS _ j.2.1).1 = g then qRelCupS ρ hsd μ spS crd (K := K) εS x l m j i else 0 := by
  obtain ⟨j1, j2, ⟨⟩⟩ := j
  obtain ⟨⟩ := i
  simp only [qRelCupε, Fin.sum_univ_two, Matrix.add_apply, krW_apply, qRelM₀ε, qRelBtε, qCupBitε, qRelCupS]
  have hs1 : ((splitW spS [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (j1, j2, ())).1.1 = (spS _ j1).1 := rfl
  have hs2 : ((splitW spS [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (j1, j2, ())).1.2.1 = (spS _ j2).1 := rfl
  have hb1 : ((splitW spS [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (j1, j2, ())).2.1 = (spS _ j1).2 := rfl
  have hb2 : ((splitW spS [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (j1, j2, ())).2.2.1 = (spS _ j2).2 := rfl
  rw [hs1, hs2, hb1, hb2]
  generalize rdS (ρ.letter x) (spS _ j2).1 = r
  generalize εS (ρ.letter x) m l (spS _ j2).1 = e
  fin_cases r <;> fin_cases e <;> fin_cases g <;>
    by_cases hp : (spS _ j1).1 = relPartner ρ hsd crd x (spS _ j2).1 <;>
    by_cases hb : (spS _ j1).2.val = (spS _ j2).2.val <;>
    by_cases hc : (spS _ j2).2.val = 1 <;> simp [hp, hb, hc]

end CupsAt

section CodesAt

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {K : Type} [CommRing K] {kt : ℕ}
  {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  {dQ : Fin Tb.letters → ℕ}
  (BE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output pa.1.1))
      (WordIdx dQ ((withReaders Tb.signature).input pa.1.1)) K)
  (cupE : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)
  (σ : K →+* K)
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (hBE : ∀ t (pa : Σ a : RefAtom (withReaders Tb.signature), E a), BE t pa = Bf t pa.1)

include hBE in
/-- **A coded coupon has at every index its local matrix**, the blocks of the indexed coupons being those of the
coupons. -/
theorem qMatUE_coupon (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
      Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)
    (a b : Fin kt → Fin D) (x : J₀) (bb : Bool) (k : Fin (withReaders Tb.signature).coupons)
    (rs : TagRefsL (1 + 2 * N)) (s : qIdxE E rs (Fin.castAdd Tb.letters k)) :
    qMatUE ρ roleOf tagTr lineR BE cupE σ a b x ⟨(bb, Fin.castAdd Tb.letters k, rs), s⟩ =
      qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x (bb, Fin.castAdd Tb.letters k, rs) := by
  have h0 : qLocGenE ρ roleOf tagTr lineR BE cupE a b x (Fin.castAdd Tb.letters k) rs s =
      qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.castAdd Tb.letters k) rs := by
    rw [qLocBase_eq_gen]
    simp only [qLocGen, qLocGenE, Fin.addCases_left, hBE]
  cases bb
  · exact h0
  · show (qLocGenE ρ roleOf tagTr lineR BE cupE a b x (Fin.castAdd Tb.letters k) rs s)ᵀ.map σ =
      (qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.castAdd Tb.letters k) rs)ᵀ.map σ
    rw [h0]

/-- **The cup or cap of a letter at a sector has its local matrix with the cups at that sector.** -/
theorem qMatUE_cup (a b : Fin kt → Fin D) (x : J₀) (bb : Bool) (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N))
    (s : qIdxE E rs (Fin.natAdd (withReaders Tb.signature).coupons a')) :
    qMatUE ρ roleOf tagTr lineR BE cupE σ a b x ⟨(bb, Fin.natAdd (withReaders Tb.signature).coupons a', rs), s⟩ =
      qMatU ρ roleOf tagTr lineR Bf hsupp σ (fun x' l m => cupE x' l m (cast (qIdxE_cup E rs a') s)) a b x
        (bb, Fin.natAdd (withReaders Tb.signature).coupons a', rs) := by
  have h0 : qLocGenE ρ roleOf tagTr lineR BE cupE a b x (Fin.natAdd (withReaders Tb.signature).coupons a') rs s =
      qLocBase ρ roleOf tagTr lineR Bf hsupp (fun x' l m => cupE x' l m (cast (qIdxE_cup E rs a') s)) a b x
        (Fin.natAdd (withReaders Tb.signature).coupons a') rs := by
    rw [qLocBase_eq_gen]
    simp only [qLocGen, qLocGenE, Fin.addCases_right]
  cases bb
  · exact h0
  · show (qLocGenE ρ roleOf tagTr lineR BE cupE a b x (Fin.natAdd (withReaders Tb.signature).coupons a') rs
        s)ᵀ.map σ =
      (qLocBase ρ roleOf tagTr lineR Bf hsupp (fun x' l m => cupE x' l m (cast (qIdxE_cup E rs a') s)) a b x
        (Fin.natAdd (withReaders Tb.signature).coupons a') rs)ᵀ.map σ
    rw [h0]

variable (eC : ∀ (k : Fin (withReaders Tb.signature).coupons) (r : TagRefs), E (k, r))
  (gC : Fin Tb.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → Fin 2)

/-- **The sector read off the configuration and the outer labels of the cup of a letter.** -/
abbrev qCupSecAt (z : List (Fin D) × List (Fin D)) (x : J₀) (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N)) :
    Fin 2 :=
  gC a' (refConfigL z rs).1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z rs).2.1)
    ((refConfigL z rs).2.2.getD 0 labDflt) ((refConfigL z rs).2.2.getD 1 labDflt)

/-- **The cup or cap of a letter at the index read off its configuration** has its local matrix with the cups at the
sector read there. -/
theorem qMatUE_cupIdx (a b : Fin kt → Fin D) (x : J₀) (bb : Bool) (a' : Fin Tb.letters)
    (rs : TagRefsL (1 + 2 * N)) :
    qMatUE ρ roleOf tagTr lineR BE cupE σ a b x ⟨(bb, Fin.natAdd (withReaders Tb.signature).coupons a', rs),
        qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) x (bb, Fin.natAdd _ a', rs)⟩ =
      qMatU ρ roleOf tagTr lineR Bf hsupp σ
        (fun x' l m => cupE x' l m (qCupSecAt tagTr lineR gC (List.ofFn a, List.ofFn b) x a' rs)) a b x
        (bb, Fin.natAdd (withReaders Tb.signature).coupons a', rs) := by
  rw [qMatUE_cup ρ roleOf tagTr lineR BE cupE σ Bf hsupp a b x bb a' rs]
  congr 3
  funext x' l m
  congr 1
  simp only [qIdxCode, qIdxC, Fin.addCases_right, cast_cast, cast_eq]

end CodesAt

section ValueCongr

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- **Two families agreeing at the atoms of an expression with its atoms changed give it the same value.** -/
theorem value_mapAtomsG_congr {B : Type} {inpB outB : B → List (Fin n)}
    (F F' : ∀ b, Matrix (WordIdx dim (outB b)) (WordIdx dim (inpB b)) K) (f : A → B)
    (hi' : ∀ a, inpB (f a) = inp a) (ho' : ∀ a, outB (f a) = out a) (h : ∀ a, F' (f a) = F (f a)) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      PExpr.value dim F' (PExpr.mapAtomsG f hi' ho' e) = PExpr.value dim F (PExpr.mapAtomsG f hi' ho' e)
  | _, _, .atom a => by
    simp only [PExpr.mapAtomsG]
    rw [value_castP, value_castP]
    show (F' (f a)).submatrix _ _ = (F (f a)).submatrix _ _
    rw [h a]
  | _, _, .id _ => rfl
  | _, _, .comp e₁ e₂ => by
    simp only [PExpr.mapAtomsG]
    exact value_comp_congr F F' (value_mapAtomsG_congr F F' f hi' ho' h e₁)
      (value_mapAtomsG_congr F F' f hi' ho' h e₂)
  | _, _, .tensor e₁ e₂ => by
    simp only [PExpr.mapAtomsG]
    exact value_tensor_congr F F' (value_mapAtomsG_congr F F' f hi' ho' h e₁)
      (value_mapAtomsG_congr F F' f hi' ho' h e₂)

/-- **Two families agreeing at an atom give it the same value.** -/
theorem value_castP_atom_congr (F F' : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (a : A)
    {u v : List (Fin n)} (hu : inp a = u) (hv : out a = v) (h : F' a = F a) :
    PExpr.value dim F' (castP hu hv (.atom a)) = PExpr.value dim F (castP hu hv (.atom a)) := by
  rw [value_castP, value_castP]
  show (F' a).submatrix _ _ = (F a).submatrix _ _
  rw [h]

end ValueCongr

section ComparisonE

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {sd : ℕ} [NeZero sd] {s : Fin Tb.letters → ℕ}
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (μ : Fin Tb.letters → ℕ) {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd) {K : Type} [Field K]
  (rdS : ∀ y, Fin (sd ^ s y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (hBflag : ∀ t k (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' → Bf t (k, r) = Bf t (k, r'))
  (σ : K →+* K) (hσ : ∀ z, σ (σ z) = z)
  {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  (BE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output pa.1.1))
      (WordIdx dQ ((withReaders Tb.signature).input pa.1.1)) K)
  (hBE : ∀ t (pa : Σ a : RefAtom (withReaders Tb.signature), E a), BE t pa = Bf t pa.1)
  (eC : ∀ (k : Fin (withReaders Tb.signature).coupons) (r : TagRefs), E (k, r))
  (gC : Fin Tb.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → Fin 2)

open scoped Notation.CupS_CupG_etc

set_option hygiene false in
local notation "ME" => (fun (y : J₀) (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) =>
  qMatUE ρ roleOf tagTr lineR BE (fun x l m g => qRelCupε ρ hsd μ spS crd (K := K) rdS εS x l m g) σ a b y
    ⟨o, qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) y o⟩)

/-- **The selection of the letter legs of a rotation by their sectors**: at the letter `i`, the coordinates whose
sector at the labels of the walk is the sector read off the cup of the letter. -/
abbrev QSecSel (a b : Fin kt → Fin D) (y : J₀) (ctx : List (LabRef (1 + 2 * N))) (e' : J₀ ≃ J₀)
    (vs : List (LabVal D (1 + 2 * N))) (Lx : List (CompiledLetter N × LabRef (1 + 2 * N))) :
    ℕ → ∀ xi : CompiledLetter N × LabRef (1 + 2 * N), Fin (dQ (ρ.letter xi.1)) → Prop :=
  fun i xi o => εS (ρ.letter xi.1) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (e' y) (vs.take i))
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (e' y) (vs.take (i + 1))) (spS _ o).1 =
    qCupSecAt tagTr lineR gC (List.ofFn a, List.ofFn b) y (ρ.letter xi.1)
      (qNoRefs, ctx ++ bentLabs ((Lx.drop (i + 1)).map Prod.snd), [revLab xi.2, xi.2])

include hBE in
/-- **The indexed codes at the indices read off the codes agree with the codes at the coupons.** -/
theorem qMatUE_idx_coupon (a b : Fin kt → Fin D) (y : J₀)
    (g : Fin (withReaders Tb.signature).coupons × TagRefsL (1 + 2 * N) →
      Fin (withReaders Tb.signature).coupons × TagRefsL (1 + 2 * N))
    (c : Fin (withReaders Tb.signature).coupons × TagRefsL (1 + 2 * N)) :
    (ME) y (qCouponCode g c) = (MS) y (qCouponCode g c) :=
  qMatUE_coupon ρ roleOf tagTr lineR BE _ σ Bf hsupp hBE CupS a b y false (g c).1 (g c).2 _

include hσ in
/-- **The indexed codes at the indices read off the codes exchange to their conjugate transposes.** -/
theorem qMatUE_idx_swap (a b : Fin kt → Fin D) (y : J₀)
    (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) :
    HEq ((ME) y (qSwap o)) (((ME) y o)ᵀ.map σ) := by
  obtain ⟨_ | _, i, rs⟩ := o
  · exact HEq.rfl
  · apply heq_of_eq
    ext j k'
    exact (hσ _).symm

include hBE hBflag hσ in
/-- **The coded copies have the same value at the indexed codes at the indices read off the codes.** -/
theorem value_qCopyE_idx (a b : Fin kt → Fin D) (y : J₀)
    (g : Fin (withReaders Tb.signature).coupons × TagRefsL (1 + 2 * N) →
      Fin (withReaders Tb.signature).coupons × TagRefsL (1 + 2 * N)) (hg : ∀ a, (g a).1 = a.1)
    {u v : List (Fin Tb.letters)} (P' : RefExprL (withReaders Tb.signature) (1 + 2 * N) u v) :
    PExpr.value dQ ((ME) y) (qCopyE ρ g hg P') = PExpr.value dQ ((MS) y) (qCopyE ρ g hg P') :=
  value_mapAtomsG_congr ((MS) y) ((ME) y) (qCouponCode g) (qInpQ_coupon ρ g hg) (qOutQ_coupon ρ g hg)
    (fun c => qMatUE_idx_coupon ρ roleOf tagTr lineR hsd μ spS crd rdS εS Bf hsupp σ BE hBE eC gC a b y g c) P'

include hBflag hσ in
/-- **A rotation has the same value at the indexed codes at the indices read off the codes and at the codes with
the signed relaxed cups**, when the rotated state has the same value at both and vanishes off the coordinates of the
letter legs whose sector at the labels of the walk is the sector read off the cup of the letter (`hES`). -/
theorem value_qRotE_idx (a b : Fin kt → Fin D) (y : J₀) (ctx : List (LabRef (1 + 2 * N)))
    (Lx : List (CompiledLetter N × LabRef (1 + 2 * N))) (vs : List (LabVal D (1 + 2 * N))) (e' : J₀ ≃ J₀)
    {r₀ : List (Fin Tb.letters)}
    (Ex : PExpr (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (qInpQ ρ) (qOutQ ρ) []
      (Lx.map (fun x => ρ.letter x.1) ++ r₀))
    (RL : QRotLocal ρ (qBlkU ρ Bf σ CupS a b) (tagSteps tagTr) (codeTrOf lineR) ctx Lx vs e' (MS))
    (RLg : ∀ g : Fin 2, QRotLocal ρ (qBlkU ρ Bf σ (CupG g) a b) (tagSteps tagTr) (codeTrOf lineR) ctx Lx vs e'
      (qMatU ρ roleOf tagTr lineR Bf hsupp σ (CupG g) a b))
    (hE : PExpr.value dQ ((ME) y) Ex = PExpr.value dQ ((MS) y) Ex)
    (hES : ∀ z, PExpr.value dQ ((MS) y) Ex z () ≠ 0 →
      SelI (fun x => ρ.letter x.1) (QSecSel ρ tagTr lineR μ spS εS gC a b y ctx e' vs Lx) Lx r₀ z) :
    PExpr.value dQ ((ME) y) (qRotE ρ ctx Lx Ex) = PExpr.value dQ ((MS) y) (qRotE ρ ctx Lx Ex) := by
  refine value_rotWordG_congrI (fun x => ρ.letter x.1) (fun x => ρ.letter (CompiledLetter.dualL x.1))
    (qCupCode ρ false ctx) (qCupCode ρ true ctx) (qInpQ_cup ρ ctx) (qOutQ_cup ρ ctx) (qInpQ_cap ρ ctx)
    (qOutQ_cap ρ ctx) ((MS) y) ((ME) y) Lx Ex (QSecSel ρ tagTr lineR μ spS εS gC a b y ctx e' vs Lx) ?_ ?_ ?_ hE hES
  · intro i hi d e₀
    set gi := qCupSecAt tagTr lineR gC (List.ofFn a, List.ofFn b) y (ρ.letter Lx[i].1)
      (qNoRefs, ctx ++ bentLabs ((Lx.drop (i + 1)).map Prod.snd), [revLab Lx[i].2, Lx[i].2]) with hgi
    have hM := value_castP_atom_congr (qMatU ρ roleOf tagTr lineR Bf hsupp σ (CupG gi) a b y) ((ME) y)
      (qCupCode ρ false ctx (Lx.drop (i + 1)) Lx[i]) (qInpQ_cup ρ ctx _ _) (qOutQ_cup ρ ctx _ _)
      (qMatUE_cupIdx ρ roleOf tagTr lineR BE (fun x l m g => qRelCupε ρ hsd μ spS crd (K := K) rdS εS x l m g) σ Bf
        hsupp eC gC a b y false (ρ.letter Lx[i].1) _)
    rw [hM, (RLg gi).1 y i hi, RL.1 y i hi]
    dsimp only
    rw [lvalB_qCup_cupPath, lvalB_qCup_cupPath, qRelCupε_apply ρ hsd μ spS crd (K := K) rdS εS _ _ _ gi _ _]
    dsimp only [QSecSel]
    split_ifs <;> rfl
  · intro i hi d e₀
    set gi := qCupSecAt tagTr lineR gC (List.ofFn a, List.ofFn b) y (ρ.letter Lx[i].1)
      (qNoRefs, ctx ++ bentLabs ((Lx.drop (i + 1)).map Prod.snd), [revLab Lx[i].2, Lx[i].2]) with hgi
    have hM := value_castP_atom_congr (qMatU ρ roleOf tagTr lineR Bf hsupp σ (CupG gi) a b y) ((ME) y)
      (qCupCode ρ true ctx (Lx.drop (i + 1)) Lx[i]) (qInpQ_cap ρ ctx _ _) (qOutQ_cap ρ ctx _ _)
      (qMatUE_cupIdx ρ roleOf tagTr lineR BE (fun x l m g => qRelCupε ρ hsd μ spS crd (K := K) rdS εS x l m g) σ Bf
        hsupp eC gC a b y true (ρ.letter Lx[i].1) _)
    rw [hM, (RLg gi).2 y i hi, RL.2 y i hi]
    dsimp only
    rw [lvalB_qCap_cupPath, lvalB_qCap_cupPath, qRelCupε_apply ρ hsd μ spS crd (K := K) rdS εS _ _ _ gi _ _]
    dsimp only [QSecSel]
    split_ifs
    · rfl
    · exact map_zero σ
  · intro i hi d e₀ e₁ h1 h2
    rw [RL.1 y i hi] at h1
    rw [RL.2 y i hi] at h2
    dsimp only at h1 h2
    rw [lvalB_qCup_cupPath] at h1
    rw [lvalB_qCap_cupPath] at h2
    exact qRelCupS_det ρ hsd spS crd εS _ _ _ _ _ d e₀ e₁ h1 (fun h0 => h2 (by rw [h0, map_zero]))

include hBE hBflag hσ in
/-- **The labelled four-copy expression has the same value at the indexed codes at the indices read off the codes and
at the codes with the signed relaxed cups** (Lemmas 17.27 and 17.26), when the states of its two rotations vanish off
the coordinates of the letter legs whose sector at the labels of the walk is the sector read off the cup of the letter
(`hES₁`, `hES₂`). -/
theorem value_qCmpExpr_idx (a b : Fin kt → Fin D) (y : J₀) (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (r : List (CompiledLetter N))
    (P : RefExprL (withReaders Tb.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter))
    (hES₁ : ∀ z, PExpr.value dQ ((MS) y) (castP rfl
        (by rw [map_qWhichX]; simp : (Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter =
          (qWhichX true Lx).map (fun x => ρ.letter x.1) ++ ((Ux.map Prod.fst).map ρ.letter ++ r.map ρ.letter))
        (qCopyE ρ (fun c => qPrependAtom ((Lx.map Prod.snd).map (whichLabRef false) ++
          bentLabs ((Lx.map Prod.snd).map (whichLabRef true))) (qWhichAtom true c)) (qPrependWhich_fst _ true) P))
        z () ≠ 0 →
      SelI (fun x => ρ.letter x.1) (QSecSel ρ tagTr lineR μ spS εS gC a b y ((Lx.map Prod.snd).map (whichLabRef false))
        (wiresEquiv (Λ := J₀) (tagSteps tagTr) (codeTrOf lineR)
          (((Lx.map Prod.snd).map (whichLabRef false) ++ bentLabs ((Lx.map Prod.snd).map (whichLabRef true))).map
            (refLab (List.ofFn a, List.ofFn b))))
        (((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))) (qWhichX true Lx))
        (qWhichX true Lx) ((Ux.map Prod.fst).map ρ.letter ++ r.map ρ.letter) z)
    (hES₂ : ∀ z, PExpr.value dQ ((MS) y) (castP rfl
        (by rw [map_qWhichX]; simp : (Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter =
          (qWhichX true (Lx ++ Ux)).map (fun x => ρ.letter x.1) ++ r.map ρ.letter)
        (qCopyE ρ (fun c => qPrependAtom ((Lx.map Prod.snd).map (whichLabRef false) ++
          (Ux.map Prod.snd).map (whichLabRef true) ++
          bentLabs ((Lx.map Prod.snd ++ Ux.map Prod.snd).map (whichLabRef true))) (qWhichAtom true c))
          (qPrependWhich_fst _ true) P))
        z () ≠ 0 →
      SelI (fun x => ρ.letter x.1) (QSecSel ρ tagTr lineR μ spS εS gC a b y
        ((Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true))
        (wiresEquiv (Λ := J₀) (tagSteps tagTr) (codeTrOf lineR)
          (((Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true) ++
            bentLabs ((Lx.map Prod.snd ++ Ux.map Prod.snd).map (whichLabRef true))).map
            (refLab (List.ofFn a, List.ofFn b))))
        (((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))) (qWhichX true (Lx ++ Ux)))
        (qWhichX true (Lx ++ Ux)) (r.map ρ.letter) z) :
    PExpr.value dQ ((ME) y) (qCmpExpr ρ Lx Ux r P) = PExpr.value dQ ((MS) y) (qCmpExpr ρ Lx Ux r P) := by
  set tS := tagSteps (J₀ := J₀) tagTr with htS
  set cS := codeTrOf lineR with hcS
  set za := List.ofFn a with hza
  set zb := List.ofFn b with hzb
  set vsB := ((Lx ++ Ux).map Prod.snd).map (refLab (zb, zb)) with hvsB
  have hTB : vsB.take Lx.length = (Lx.map Prod.snd).map (refLab (zb, zb)) := by
    rw [hvsB, List.map_append, List.map_append, List.take_left' (by simp)]
  have hTB2 : vsB.take (Lx.length + Ux.length) = ((Lx ++ Ux).map Prod.snd).map (refLab (zb, zb)) := by
    rw [hvsB, List.take_of_length_le (by simp)]
  set ctx₁ := (Lx.map Prod.snd).map (whichLabRef false) ++ bentLabs ((Lx.map Prod.snd).map (whichLabRef true))
    with hctx₁
  set ctx₂ := (Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true) ++
    bentLabs ((Lx.map Prod.snd ++ Ux.map Prod.snd).map (whichLabRef true)) with hctx₂
  set e₁' := wiresEquiv (Λ := J₀) tS cS (ctx₁.map (refLab (za, zb))) with he₁'
  set e₂' := wiresEquiv (Λ := J₀) tS cS (ctx₂.map (refLab (za, zb))) with he₂'
  have hbp : ∀ (S : List (LabRef (1 + 2 * N))), (bentLabs (S.map (whichLabRef true))).map (refLab (za, zb)) =
      (bentLabs S).map (refLab (zb, zb)) := fun S => by
    rw [map_refLab_bent_which]; rfl
  have he₁ : ∀ y, e₁' y = wiresLabel tS cS (wiresLabel tS cS y
      (((Lx.map Prod.snd).map (whichLabRef false)).map (refLab (za, zb))))
      ((bentLabs (Lx.map Prod.snd)).map (refLab (zb, zb))) := fun y => by
    rw [he₁', wiresEquiv_apply, hctx₁, List.map_append, wiresLabel_append, hbp]
  have he₂ : ∀ y, e₂' y = wiresLabel tS cS (wiresLabel tS cS y
      (((Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true)).map
        (refLab (za, zb))))
      ((bentLabs ((Lx ++ Ux).map Prod.snd)).map (refLab (zb, zb))) := fun y => by
    rw [he₂', wiresEquiv_apply, hctx₂, List.map_append (f := refLab (za, zb)) (l₁ := _ ++ _), wiresLabel_append,
      List.map_append (f := Prod.snd) (l₁ := Lx) (l₂ := Ux), hbp]
  have HR := qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf) (hsupp := hsupp)
    (σ := σ) (cupQ := CupS) (hBflag := hBflag) hσ a b
  have HG := fun g : Fin 2 => qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf)
    (hsupp := hsupp) (σ := σ) (cupQ := CupG g) (hBflag := hBflag) hσ a b
  have hswE := value_swap_of_heq σ ((ME) y) qSwap (qInpQ_swap ρ) (qOutQ_swap ρ)
    (qMatUE_idx_swap ρ roleOf tagTr lineR hsd μ spS crd rdS εS σ hσ BE eC gC a b y)
  have hswS := value_swap_of_heq σ ((MS) y) qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) (HR.swapM y)
  have hcp := fun g hg {u v : List (Fin Tb.letters)} (P' : RefExprL (withReaders Tb.signature) (1 + 2 * N) u v) =>
    value_qCopyE_idx ρ roleOf tagTr lineR hsd μ spS crd rdS εS Bf hsupp hBflag σ hσ BE hBE eC gC a b y g hg P'
  dsimp only [qCmpExpr]
  refine value_comp_congr _ _ (value_comp_congr _ _ (value_comp_congr _ _ ?_ (value_castP_congr _ _ _ _
    (value_tensor_congr _ _ (value_id_congr _ _ _) (value_tensor_congr _ _ (value_castP_congr _ _ _ _ ?_)
      (value_id_congr _ _ _))))) (value_castP_congr _ _ _ _ (value_tensor_congr _ _ (value_id_congr _ _ _)
        (value_tensor_congr _ _ ?_ (value_id_congr _ _ _))))) ?_
  · exact hcp _ _ P
  · exact value_qRotE_idx ρ roleOf tagTr lineR hsd μ spS crd rdS εS Bf hsupp hBflag σ hσ BE eC gC a b y _ _ vsB e₁' _
      (qRotLocal_of ρ tagTr lineR _ za zb _ Lx vsB e₁' _ hTB he₁ (HR.cup · _) (HR.cap · _))
      (fun g => qRotLocal_of ρ tagTr lineR _ za zb _ Lx vsB e₁' _ hTB he₁ ((HG g).cup · _) ((HG g).cap · _))
      (value_castP_congr _ _ _ _ (hcp _ _ P)) hES₁
  · refine (value_flipG σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) _ hswE _).trans
      ((congrArg (fun X => Xᵀ.map σ) ?_).trans (value_flipG σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) _ hswS _).symm)
    exact value_castP_congr _ _ _ _ (value_qRotE_idx ρ roleOf tagTr lineR hsd μ spS crd rdS εS Bf hsupp hBflag σ hσ
      BE eC gC a b y _ _ vsB e₂' _
      (qRotLocal_of ρ tagTr lineR _ za zb _ (Lx ++ Ux) vsB e₂' _ (by rw [List.length_append]; exact hTB2) he₂
        (HR.cup · _) (HR.cap · _))
      (fun g => qRotLocal_of ρ tagTr lineR _ za zb _ (Lx ++ Ux) vsB e₂' _ (by rw [List.length_append]; exact hTB2)
        he₂ ((HG g).cup · _) ((HG g).cap · _))
      (value_castP_congr _ _ _ _ (hcp _ _ P)) hES₂)
  · rw [value_flipG σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) _ hswE,
      value_flipG σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) _ hswS, hcp _ _ P]

end ComparisonE

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
