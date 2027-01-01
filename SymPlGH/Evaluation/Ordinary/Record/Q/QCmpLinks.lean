module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapLinksOf

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value link of the comparison template of a type Q record

See Lemmas 17.26 and 17.27.

The printed comparison template of a group is the Q template of the labelled four-copy expression of codes
(`qCmpTOf_eq`). Over blocks of the codes that do not read the label references (the blocks of the forgotten atoms at
the tuple of the copy, the conjugate transposed blocks for the reflected codes, the pure cups for the cups of the
letters), the labelled evaluation of the labelled four-copy expression is that of the four-copy expression `cmpE`
(`lvalB_qCmpExpr`). Hence a comparison template reading the labelled four-copy expression with these blocks decides
the four-copy comparison (`qLinks_hcmp_reads`).

The comparison of the two evaluations is structural: an expression with its atoms changed along a map
(`lvalB_mapAtomsG`), the reflection along an exchange of the atoms (`lvalB_flipG`), and the rotations with cups and
caps depending on the letters after them, compared with the rotations of `cmpE` (`lvalB_rotWordG_heq`), the words of
the two sides agreeing up to an equality of lists.

`qCapLinks_reads` assembles the links of the prefix witness for the printed templates from the frames, the average of
the closed values and the readings of all the printed templates, and `qCapWitnessDataQ` is the data of the cap rule
with the costed print of the steps of the coded layers (`qStepsProgram`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-! ## Labelled evaluations along words that agree -/

section Generic

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {A A' : Type} {inp out : A → List (Fin n)} {inp' out' : A' → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
  (blk' : ∀ a, Path Λ (inp' a) → Path Λ (out' a) → Matrix (WordIdx dim (out' a)) (WordIdx dim (inp' a)) K)

/-- The block value of a cast expression is heterogeneously equal to that of the expression. -/
theorem lvalB_castP_heq {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : PExpr A inp out u v) :
    HEq (lvalB blk (castP hu hv e)) (lvalB blk e) := by
  subst hu; subst hv; rfl

/-- The block value of a composite respects heterogeneous equality. -/
theorem lvalB_comp_heq {u v w u' v' w' : List (Fin n)} (hu : u = u') (hv : v = v') (hw : w = w')
    {f : PExpr A inp out u v} {g : PExpr A inp out v w} {f' : PExpr A' inp' out' u' v'} {g' : PExpr A' inp' out' v' w'}
    (hf : HEq (lvalB blk f) (lvalB blk' f')) (hg : HEq (lvalB blk g) (lvalB blk' g')) :
    HEq (lvalB blk (.comp f g)) (lvalB blk' (.comp f' g')) := by
  subst hu; subst hv; subst hw
  exact heq_of_eq (show lvalB blk g * lvalB blk f = lvalB blk' g' * lvalB blk' f' by
    rw [eq_of_heq hf, eq_of_heq hg])

/-- The block value of a tensor product respects heterogeneous equality. -/
theorem lvalB_tensor_heq {u v u₂ v₂ u' v' u₂' v₂' : List (Fin n)} (h₁ : u = u') (h₂ : v = v') (h₃ : u₂ = u₂')
    (h₄ : v₂ = v₂') {f : PExpr A inp out u v} {g : PExpr A inp out u₂ v₂} {f' : PExpr A' inp' out' u' v'}
    {g' : PExpr A' inp' out' u₂' v₂'} (hf : HEq (lvalB blk f) (lvalB blk' f'))
    (hg : HEq (lvalB blk g) (lvalB blk' g')) :
    HEq (lvalB blk (.tensor f g)) (lvalB blk' (.tensor f' g')) := by
  subst h₁; subst h₂; subst h₃; subst h₄
  refine heq_of_eq ?_
  funext y x
  simp only [lvalB, eq_of_heq hf, eq_of_heq hg]

/-- The block value of an identity respects heterogeneous equality. -/
theorem lvalB_id_heq {w w' : List (Fin n)} (h : w = w') :
    HEq (lvalB blk (PExpr.id (A := A) (inp := inp) (out := out) w))
      (lvalB blk' (PExpr.id (A := A') (inp := inp') (out := out') w')) := by
  subst h; rfl

/-- Conjugate transposition respects heterogeneous equality. -/
theorem heq_transpose_map (σ : K →+* K) {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    {X : Matrix (Path Λ v × WordIdx dim v) (Path Λ u × WordIdx dim u) K}
    {X' : Matrix (Path Λ v' × WordIdx dim v') (Path Λ u' × WordIdx dim u') K} (h : HEq X X') :
    HEq (Xᵀ.map σ) (X'ᵀ.map σ) := by
  subst hu; subst hv
  rw [eq_of_heq h]

/-- **An expression with its atoms changed along a map that keeps their words** has the labelled evaluation of the
expression, when every changed atom, transported to the words of the atom, has the labelled evaluation of the atom. -/
theorem lvalB_mapAtomsG (f : A → A') (hi : ∀ a, inp' (f a) = inp a) (ho : ∀ a, out' (f a) = out a)
    (hat : ∀ a, lvalB blk' (castP (hi a) (ho a) (.atom (f a))) = lvalB blk (.atom a)) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), lvalB blk' (PExpr.mapAtomsG f hi ho e) = lvalB blk e
  | _, _, .atom a => hat a
  | _, _, .id _ => rfl
  | _, _, .comp e₁ e₂ => by
    show lvalB blk' (PExpr.mapAtomsG f hi ho e₂) * lvalB blk' (PExpr.mapAtomsG f hi ho e₁) =
      lvalB blk e₂ * lvalB blk e₁
    rw [lvalB_mapAtomsG f hi ho hat e₁, lvalB_mapAtomsG f hi ho hat e₂]
  | _, _, .tensor e₁ e₂ => by
    funext y x
    simp only [PExpr.mapAtomsG, lvalB, lvalB_mapAtomsG f hi ho hat e₁, lvalB_mapAtomsG f hi ho hat e₂]

/-- **The reflection along an exchange of the atoms has the conjugate transposed labelled evaluation**, when every
exchanged atom, transported to the reversed words, has the conjugate transposed labelled evaluation of the atom. -/
theorem lvalB_flipG (σ : K →+* K) (sw : A → A) (hi : ∀ a, inp (sw a) = out a) (ho : ∀ a, out (sw a) = inp a)
    (hsw : ∀ a, lvalB blk (castP (hi a) (ho a) (.atom (sw a))) = (lvalB blk (.atom a))ᵀ.map σ) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      lvalB blk (PExpr.flipG sw hi ho e) = (lvalB blk e)ᵀ.map σ
  | _, _, .atom a => hsw a
  | _, _, .id _ => by
    show (1 : Matrix _ _ K) = (1 : Matrix _ _ K)ᵀ.map σ
    rw [Matrix.transpose_one, Matrix.map_one σ σ.map_zero σ.map_one]
  | _, _, .comp f g => by
    show lvalB blk (PExpr.flipG sw hi ho f) * lvalB blk (PExpr.flipG sw hi ho g) = (lvalB blk g * lvalB blk f)ᵀ.map σ
    rw [lvalB_flipG σ sw hi ho hsw f, lvalB_flipG σ sw hi ho hsw g, Matrix.transpose_mul, Matrix.map_mul]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    show lvalB blk (.comp (.tensor (.id v) (PExpr.flipG sw hi ho g)) (.tensor (PExpr.flipG sw hi ho f) (.id u'))) = _
    rw [lvalB_tensor_id_comp blk (PExpr.flipG sw hi ho f) (PExpr.flipG sw hi ho g)]
    funext y x
    show lvalB blk (PExpr.flipG sw hi ho f) _ _ * lvalB blk (PExpr.flipG sw hi ho g) _ _ =
      σ (lvalB blk f _ _ * lvalB blk g _ _)
    rw [lvalB_flipG σ sw hi ho hsw f, lvalB_flipG σ sw hi ho hsw g, map_mul]
    rfl

end Generic

/-! ## Rotations along words that agree -/

section Rotations

variable {n N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {A A' : Type} {inp out : A → List (Fin n)} {inp' out' : A' → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
  (blk' : ∀ a : A' ⊕ A', Path Λ (inpR inp' out' a) → Path Λ (outR inp' out' a) →
    Matrix (WordIdx dim (outR inp' out' a)) (WordIdx dim (inpR inp' out' a)) K)
  {X : Type} (lt dl : X → Fin n) (cupA capA : List X → X → A) (hci : ∀ l x, inp (cupA l x) = [])
  (hco : ∀ l x, out (cupA l x) = [dl x, lt x]) (hpi : ∀ l x, inp (capA l x) = [dl x, lt x])
  (hpo : ∀ l x, out (capA l x) = []) (letter : CompiledLetter N → Fin n) (cup : CompiledLetter N → A')
  (hin : ∀ x, inp' (cup x) = []) (hout : ∀ x, out' (cup x) = [letter (CompiledLetter.dualL x), letter x])
  (φ : X → CompiledLetter N) (hlt : ∀ x, lt x = letter (φ x))
  (hdl : ∀ x, dl x = letter (CompiledLetter.dualL (φ x)))
  (hcup : ∀ l x, HEq (lvalB blk (.atom (cupA l x)))
    (lvalB blk' (PExpr.atom (inp := inpR inp' out') (out := outR inp' out') (Sum.inl (cup (φ x))))))
  (hcap : ∀ l x, HEq (lvalB blk (.atom (capA l x)))
    (lvalB blk' (PExpr.atom (inp := inpR inp' out') (out := outR inp' out') (Sum.inr (cup (φ x))))))

include hlt hdl hcup hcap in
/-- **The rotation by a letter with its cup and cap** has the labelled evaluation of the rotation of `cmpE` by the
letter, when the rotated expressions, the cups and the caps evaluate alike along words that agree. -/
theorem lvalB_rotLetterG_heq (rest : List X) (x : X) {r r' : List (Fin n)} (hr : r = r')
    (E : PExpr A inp out [] (lt x :: r))
    (E' : PExpr (A' ⊕ A') (inpR inp' out') (outR inp' out') [] (letter (φ x) :: r'))
    (hE : HEq (lvalB blk E) (lvalB blk' E')) :
    HEq (lvalB blk (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E))
      (lvalB blk' (rotLetterE letter cup hin hout (φ x) E')) := by
  have h1 := hlt x
  have h2 := hdl x
  unfold rotLetterG rotLetterE letterCupE letterCapE
  refine lvalB_comp_heq blk blk' ?_ ?_ ?_ (lvalB_comp_heq blk blk' ?_ ?_ ?_ ?_ ?_) ?_
  all_goals try (first | rfl | (simp [h1, h2, hr]; done))
  · exact (lvalB_castP_heq blk _ _ _).trans ((hcup rest x).trans (lvalB_castP_heq blk' _ _ _).symm)
  · refine (lvalB_castP_heq blk _ _ _).trans (HEq.trans ?_ (lvalB_castP_heq blk' _ _ _).symm)
    refine lvalB_tensor_heq blk blk' ?_ ?_ ?_ ?_ (lvalB_id_heq blk blk' ?_)
      (lvalB_tensor_heq blk blk' ?_ ?_ ?_ ?_ hE (lvalB_id_heq blk blk' ?_))
    all_goals first | rfl | simp [h1, h2, hr]
  · refine (lvalB_castP_heq blk _ _ _).trans (HEq.trans ?_ (lvalB_castP_heq blk' _ _ _).symm)
    refine lvalB_tensor_heq blk blk' ?_ ?_ ?_ ?_
      ((lvalB_castP_heq blk _ _ _).trans ((hcap rest x).trans (lvalB_castP_heq blk' _ _ _).symm))
      (lvalB_id_heq blk blk' ?_)
    all_goals first | rfl | simp [h1, h2, hr]

include hlt hdl hcup hcap in
/-- **The rotation by a list of letters with cups and caps depending on the letters after them** has the labelled
evaluation of the rotation of `cmpE` by their letters, when the rotated expressions, the cups and the caps evaluate
alike along words that agree. -/
theorem lvalB_rotWordG_heq : ∀ (Lx : List X) (l' : List (CompiledLetter N)), Lx.map φ = l' →
    ∀ {r r' : List (Fin n)}, r = r' → ∀ (E : PExpr A inp out [] (Lx.map lt ++ r))
      (E' : PExpr (A' ⊕ A') (inpR inp' out') (outR inp' out') [] (l'.map letter ++ r')),
      HEq (lvalB blk E) (lvalB blk' E') →
      HEq (lvalB blk (rotWordG lt dl cupA capA hci hco hpi hpo Lx E))
        (lvalB blk' (rotWordE letter cup hin hout l' E'))
  | [], l', hl, r, r', hr, E, E', hE => by
    subst hl
    exact (lvalB_castP_heq blk _ _ _).trans (hE.trans (lvalB_castP_heq blk' _ _ _).symm)
  | x :: Lx, l', hl, r, r', hr, E, E', hE => by
    subst hl
    have hmap : Lx.map lt = (Lx.map φ).map letter := by
      rw [List.map_map]
      exact List.map_congr_left fun y _ => hlt y
    show HEq _ (lvalB blk' (rotWordE letter cup hin hout (φ x :: Lx.map φ) E'))
    unfold rotWordG rotWordE
    refine (lvalB_castP_heq blk _ _ _).trans (HEq.trans ?_ (lvalB_castP_heq blk' _ _ _).symm)
    refine lvalB_rotWordG_heq Lx (Lx.map φ) rfl (by rw [hr, hlt x]) _ _
      ((lvalB_castP_heq blk _ _ _).trans (HEq.trans ?_ (lvalB_castP_heq blk' _ _ _).symm))
    exact lvalB_rotLetterG_heq blk blk' lt dl cupA capA hci hco hpi hpo letter cup hin hout φ hlt hdl hcup hcap Lx x
      (by rw [hmap, hr]) _ _ ((lvalB_castP_heq blk _ _ _).trans (hE.trans (lvalB_castP_heq blk' _ _ _).symm))

end Rotations

/-! ## The labelled four-copy expression and the four-copy expression -/

namespace Ribbon

section FourCopy

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin T.letters → ℕ}
  {K : Type}
  [CommRing K] (σ : K →+* K) (hσ : ∀ z, σ (σ z) = z)
  (blkQ : ∀ o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N), Path Λ (qInpQ ρ o) →
    Path Λ (qOutQ ρ o) → Matrix (WordIdx dim (qOutQ ρ o)) (WordIdx dim (qInpQ ρ o)) K)
  (M : ∀ c : CmpAtom T N, Path Λ (inpC c) → Path Λ (outC ρ c) →
    Matrix (WordIdx dim (outC ρ c)) (WordIdx dim (inpC c)) K)
  -- the reflected codes have the conjugate transposed blocks
  (hsw : ∀ o, HEq (lvalB blkQ (.atom (qSwap o))) ((lvalB blkQ (.atom o))ᵀ.map σ))
  -- the cups of the letters have the blocks of the pure cups
  (hcupQ : ∀ ctx rest x, HEq (lvalB blkQ (.atom (qCupCode ρ false ctx rest x)))
    (lvalB (matRL σ M) (PExpr.atom (inp := inpR inpC (outC ρ)) (out := outR inpC (outC ρ))
      (Sum.inl (cmpCup x.1)))))

include hsw hcupQ in
/-- The caps of the letters have the blocks of the reflected pure cups. -/
theorem lvalB_qCapCode_heq (ctx : List (LabRef (1 + 2 * N))) (rest : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (x : CompiledLetter N × LabRef (1 + 2 * N)) :
    HEq (lvalB blkQ (.atom (qCupCode ρ true ctx rest x)))
      (lvalB (matRL σ M) (PExpr.atom (inp := inpR inpC (outC ρ)) (out := outR inpC (outC ρ))
        (Sum.inr (cmpCup x.1)))) := by
  refine (hsw (qCupCode ρ false ctx rest x)).trans
    (HEq.trans ?_ (heq_of_eq (lvalB_reflectR σ M (.atom (cmpCup x.1))).symm))
  exact heq_transpose_map σ (qInpQ_cup ρ ctx rest x) (qOutQ_cup ρ ctx rest x) (hcupQ ctx rest x)

include hσ hsw hcupQ in
/-- **The labelled four-copy expression of codes has the labelled evaluation of the four-copy
expression** (Lemma 17.26), over blocks of the codes that do not read the label references: the
reflected codes with the conjugate
transposed blocks, the cups of the letters with the blocks of the pure cups, and the copies of the state with the
blocks of the copies of the atoms. -/
theorem lvalB_qCmpExpr (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N))) (r : List (CompiledLetter N))
    (P : RefExprL (withReaders T.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter))
    (Q : PExpr (BentAtom T N) inpB (outB ρ) [] ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter))
    (h0 : lvalB blkQ (qCopyE ρ (qWhichAtom false) (qWhichAtom_fst false) P) = lvalB (fun a => M (false, a)) Q)
    (hpre : ∀ ctx,
      lvalB blkQ (qCopyE ρ (fun a => qPrependAtom ctx (qWhichAtom true a)) (qPrependWhich_fst ctx true) P) =
      lvalB (fun a => M (true, a)) Q) :
    lvalB blkQ (qCmpExpr ρ Lx Ux r P) =
      lvalB (matRL σ M) (cmpE ρ (Lx.map Prod.fst) (Ux.map Prod.fst) r Q) := by
  have hE : ∀ b, lvalB (matRL σ M) (PExpr.embedR (PExpr.copyAt b Q)) = lvalB (fun a => M (b, a)) Q := fun b => by
    rw [lvalB_embedR, lvalB_copyAt]
  have hsw' : ∀ o, lvalB blkQ (castP (qInpQ_swap ρ o) (qOutQ_swap ρ o) (.atom (qSwap o))) =
      (lvalB blkQ (.atom o))ᵀ.map σ := fun o => eq_of_heq ((lvalB_castP_heq blkQ _ _ _).trans (hsw o))
  have hrot := fun ctx => lvalB_rotWordG_heq blkQ (matRL σ M) (fun x => ρ.letter x.1)
    (fun x => ρ.letter (CompiledLetter.dualL x.1)) (qCupCode ρ false ctx) (qCupCode ρ true ctx) (qInpQ_cup ρ ctx)
    (qOutQ_cup ρ ctx) (qInpQ_cap ρ ctx) (qOutQ_cap ρ ctx) ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) Prod.fst
    (fun _ => rfl) (fun _ => rfl) (hcupQ ctx) (lvalB_qCapCode_heq ρ σ blkQ M hsw hcupQ ctx)
  have hwx : ∀ (b : Bool) (Lx' : List (CompiledLetter N × LabRef (1 + 2 * N))),
      (qWhichX b Lx').map Prod.fst = Lx'.map Prod.fst := fun b Lx' => by simp [List.map_map, Function.comp_def]
  refine eq_of_heq (lvalB_comp_heq blkQ (matRL σ M) rfl rfl rfl (lvalB_comp_heq blkQ (matRL σ M) rfl rfl rfl
    (lvalB_comp_heq blkQ (matRL σ M) rfl rfl rfl (heq_of_eq (h0.trans (hE false).symm)) ?_) ?_)
    (heq_of_eq ?_))
  · refine (lvalB_castP_heq blkQ _ _ _).trans (HEq.trans ?_ (lvalB_castP_heq (matRL σ M) _ _ _).symm)
    refine lvalB_tensor_heq blkQ (matRL σ M) rfl rfl rfl rfl (lvalB_id_heq blkQ (matRL σ M) rfl)
      (lvalB_tensor_heq blkQ (matRL σ M) rfl rfl rfl rfl ?_ (lvalB_id_heq blkQ (matRL σ M) rfl))
    refine (lvalB_castP_heq blkQ _ _ _).trans ?_
    refine hrot _ _ _ (hwx true Lx) rfl _ _ ?_
    refine (lvalB_castP_heq blkQ _ _ _).trans (HEq.trans ?_ (lvalB_castP_heq (matRL σ M) _ _ _).symm)
    exact heq_of_eq ((hpre _).trans (hE true).symm)
  · refine (lvalB_castP_heq blkQ _ _ _).trans (HEq.trans ?_ (lvalB_castP_heq (matRL σ M) _ _ _).symm)
    refine lvalB_tensor_heq blkQ (matRL σ M) rfl rfl rfl rfl (lvalB_id_heq blkQ (matRL σ M) rfl)
      (lvalB_tensor_heq blkQ (matRL σ M) rfl rfl rfl rfl ?_ (lvalB_id_heq blkQ (matRL σ M) rfl))
    rw [lvalB_flipG blkQ σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) hsw', lvalB_flipR σ hσ M]
    refine heq_transpose_map σ rfl (by simp) ?_
    refine (lvalB_castP_heq blkQ _ _ _).trans ?_
    refine hrot _ _ _ (by rw [hwx true, List.map_append]) rfl _ _ ?_
    refine (lvalB_castP_heq blkQ _ _ _).trans (HEq.trans ?_ (lvalB_castP_heq (matRL σ M) _ _ _).symm)
    exact heq_of_eq ((hpre _).trans (hE true).symm)
  · rw [lvalB_flipG blkQ σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) hsw', lvalB_flipR σ hσ M, h0, hE false]

end FourCopy

/-! ## The comparison template decides the four-copy comparison -/

section Link

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

/-- Casting an expression along equal words is heterogeneously equal to the original. -/
theorem castP_heq {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {u u' v v' : List (Fin n)} (hu : u = u')
    (hv : v = v') (e : PExpr A inp out u v) : HEq (castP hu hv e) e := by
  subst hu; subst hv; rfl

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W) [NeZero Tb.letters] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {D : ℕ} [NeZero D] {sd : ℕ} [NeZero sd]
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  {m R nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (eJ : J₀ ≃ Fin nJ) (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) ×
      QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qSkelBits (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (blkQ : (Fin kt → Fin D) → (Fin kt → Fin D) →
    ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), Path J₀ (qInpQ ρ o) →
      Path J₀ (qOutQ ρ o) → Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) (qOutQ ρ o))
        (WordIdx (strandDim (d := sd) (sOf ρ)) (qInpQ ρ o)) L.K)

/-- Transport of the words of the four-copy expression along equal lists of letters. -/
theorem lvalB_cmpE_heq {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin Tb.letters → ℕ} {K : Type} [CommRing K]
    (B : ∀ a : CmpAtom Tb N ⊕ CmpAtom Tb N, Path Λ (inpR inpC (outC ρ) a) → Path Λ (outR inpC (outC ρ) a) →
      Matrix (WordIdx dim (outR inpC (outC ρ) a)) (WordIdx dim (inpR inpC (outC ρ) a)) K)
    {l₁ u₁ r₁ l₂ u₂ r₂ : List (CompiledLetter N)} (hl : l₁ = l₂) (hu : u₁ = u₂) (hr : r₁ = r₂)
    {Q₁ : PExpr (BentAtom Tb N) inpB (outB ρ) [] ((l₁ ++ u₁ ++ r₁).map ρ.letter)}
    {Q₂ : PExpr (BentAtom Tb N) inpB (outB ρ) [] ((l₂ ++ u₂ ++ r₂).map ρ.letter)} (hQ : HEq Q₁ Q₂) :
    lvalB B (cmpE ρ l₁ u₁ r₁ Q₁) = lvalB B (cmpE ρ l₂ u₂ r₂ Q₂) := by
  subst hl; subst hu; subst hr
  rw [eq_of_heq hQ]

end Link

/-! ## The links from the readings of the printed templates -/

section Reads

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] (κ : L.K →+* ℂ)
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd]
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin k) → Prop) (crd : G × Fin k ↪ Fin sd)
  (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  {m R nA nC nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (eJ : J₀ ≃ Fin nJ)

variable [NeZero Tb.letters] (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) ×
      QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qSkelBits (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))

  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))

end Reads

/-! ## The data of the cap rule of a Q record with the printed templates -/

section Producer

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.Geometry

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} {N : ℕ} {W : Type}
  (ρ : CompiledRoles Tb N W) [NeZero Tb.letters] (hN : 0 < N) {M : ℕ} [NeZero M]
  (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  (s nb : Fin Tb.letters → ℕ) {m R : ℕ}
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {D : ℕ} [NeZero D] (κ : L.K →+* ℂ) {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd] (σ : L.K →+* L.K)
  [NeZero R] {nJ : ℕ} (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) ×
      QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qSkelBits (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀)
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K ''
    (readingFamily C (L.toMatrixValuePresentation D) κ e x₀ O hO).functions (D * D)).Finite)
  (Mo : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
    ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  (record : ∀ G : NonemptyConnectedPublicGraphInput,
    (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → L.K)
  (hκσ : ∀ x, κ (σ x) = star (κ x)) (hσ : ∀ x, σ (σ x) = x)
  -- the blocks read the tags of their references
  (hMo : ∀ G (z z' : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
    (a : RefAtomL (withReaders Tb.signature) (1 + 2 * N)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) → Mo G z (forgetL a) = Mo G z' (forgetL a))
  -- a group of every input is guarded
  (hguard : ∀ G, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) <
    (compiledGroupsOf hN ρ.words collect (code G)).length)
  -- the links of the prefix witness for the printed templates at every input (`qCapLinks_reads`)
  (hlinks : ∀ G, QCapLinks ρ σ codeLetter par Tab _ tabQ qBitQ
    (readingFamily C (L.toMatrixValuePresentation D) κ e x₀ O hO) (qKerL (N := N) (sOf ρ) (Mo G))
    (compiledGroupsOf hN ρ.words collect (code G)) (qCmpTOf ρ s nb qT (compiledGroupsOf hN ρ.words collect (code G)))
    (qTestTOf ρ s nb qT (compiledGroupsOf hN ρ.words collect (code G))) (qTmpl ρ s nb qT [])
    (qTmpl ρ s nb qT (qLastCmpCodes (qPrefixSlots ρ s (compiledGroupsOf hN ρ.words collect (code G))
      (compiledGroupsOf hN ρ.words collect (code G)).length)))
    (qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s (compiledGroupsOf hN ρ.words collect (code G))
      (compiledGroupsOf hN ρ.words collect (code G)).length))) (record G))

include hcollect hcode hgroups hκσ hσ hMo hguard hlinks in
/-- **The data of the cap rule of a Q record with the printed steps** (Section 17): `qCapWitnessData` for the
reading family at one exterior label, the kernels of the labelled atoms given by blocks reading the tags of their
references, and the costed print of the steps of the coded layers (`qStepsProgram`), from the links of the prefix witness
for the printed templates at every input. -/
def qCapWitnessDataQ (hJ : Nonempty J₀) :
    CapWitnessData D (fun G => tagCount (compiledExprOf ρ hN collect (code G))) record :=
  qCapWitnessData ρ hN roleCode collect hcollect code hcode groupsP hgroups σ codeLetter par Tab _ tabQ qBitQ
    (readingFamily C (L.toMatrixValuePresentation D) κ e x₀ O hO) hfin κ (fun G => qKerL (N := N) (sOf ρ) (Mo G))
    (fun G => qCmpTOf ρ s nb qT (compiledGroupsOf hN ρ.words collect (code G)))
    (fun G => qTestTOf ρ s nb qT (compiledGroupsOf hN ρ.words collect (code G))) (fun _ => qTmpl ρ s nb qT [])
    (fun G => qTmpl ρ s nb qT (qLastCmpCodes (qPrefixSlots ρ s (compiledGroupsOf hN ρ.words collect (code G))
      (compiledGroupsOf hN ρ.words collect (code G)).length)))
    (fun G => qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s (compiledGroupsOf hN ρ.words collect (code G))
      (compiledGroupsOf hN ρ.words collect (code G)).length)))
    record (qStepsProgram ρ roleCode groupsP s nb qT) (qStepsProgram_run ρ hN roleCode collect code groupsP hgroups s nb qT) hκσ
    hσ hJ (fun G => readsRefs_qKerL (N := N) (sOf ρ) (Mo G) (hMo G)) hguard hlinks

end Producer

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
