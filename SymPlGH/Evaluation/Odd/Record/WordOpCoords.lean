module

public import SymPlGH.Evaluation.Odd.Record.NeutralCategory
public import SymPlGH.Evaluation.Odd.Record.WordPerm
public import SymPlGH.Evaluation.Odd.Record.SiteEven
public import SymPlGH.Evaluation.Odd.Overlap.Programs.GradedMoves
public import SymPlGH.Evaluation.Odd.Record.SiteRingMaps
public import SymPlGH.Evaluation.Odd.Overlap.SignSquare

/-!
# The coordinates of the operators of a word

See Section 15.

The coordinates and the signs of the product of the neutral algebra of a word depend on the spin dimensions and the
parities of the pieces only, over any field:
* `moveIdx`, `moveExp`: the coordinate moved by carrying a letter left past a word, with its Koszul exponent;
* `mulVal`, `wordMulMat`: the letterwise products of matrix units with the Koszul sign `∑_{i > j} |x_i| |y_j|`, and the
  site matrix of the word product;
* `opCoordsOf parity U X`: the coordinates of an operator `X` on the graded tensor product `S_U`, with the sign `τ` of
  `spinorDensity` (`spinorDensity_eq_opCoordsOf`; `opCoords` is it at the parities of the verification data); the word
  product site matrix carries `opCoordsOf X ⊗ opCoordsOf Y` to `opCoordsOf (X Y)` (`opCoordsOf_mul`), by the identity
  `τ(s, s'') = τ(s, s') + τ(s', s'') + ∑_{i > j} |x_i| |y_j|` (`graded_sum`);
* `siteIdx`, `opOf`: the site coordinate of two basis tuples and the operator of a state, the inverse of the
  coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteSwap WordSiteIdx SiteIdx siteParity sgn)
open RecordDatum
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

variable {V}
variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2} {𝕜 : Type} [Field 𝕜]

/-- The coordinate moved by `moveLeft`. -/
def moveIdx (a : Fin np) :
    ∀ (U W : List (Fin np)), WordSiteIdx (pieceSites spin parity) (U ++ a :: W) →
      WordSiteIdx (pieceSites spin parity) (a :: (U ++ W))
  | [], _, c => c
  | _ :: U, W, c => ((moveIdx a U W c.2).1, (c.1, (moveIdx a U W c.2).2))

/-- The Koszul exponent of `moveLeft`: the parity of the moved site times the parities it passes. -/
def moveExp (a : Fin np) :
    ∀ (U W : List (Fin np)), WordSiteIdx (pieceSites spin parity) (U ++ a :: W) → ZMod 2
  | [], _, _ => 0
  | _ :: U, W, c => siteParity (pieceSites spin parity) c.1 *
      siteParity (pieceSites spin parity) (moveIdx a U W c.2).1 + moveExp a U W c.2

/-- An entry of a site Kronecker product with a one-letter first factor is the product of the
    corresponding entries of the factors. -/
theorem siteKron_cons_apply {S : Overlap.SiteAlphabet} {t t' : Fin S.types}
    {X Y : List (Fin S.types)} (f : SiteMatrix ℂ S [t] [t']) (g : SiteMatrix ℂ S X Y)
    (y : SiteIdx S t') (s : WordSiteIdx S Y) (x : SiteIdx S t) (r : WordSiteIdx S X) :
    siteKron f g ((y, s) : WordSiteIdx S ([t'] ++ Y)) ((x, r) : WordSiteIdx S ([t] ++ X)) =
      f (y, ()) (x, ()) * g s r := rfl

/-- An entry of a site Kronecker product with a two-letter first factor is the product of the
    corresponding entries of the factors. -/
theorem siteKron_two_apply {S : Overlap.SiteAlphabet} {t₁ t₂ t₁' t₂' : Fin S.types}
    {X Y : List (Fin S.types)} (f : SiteMatrix ℂ S [t₁, t₂] [t₁', t₂']) (g : SiteMatrix ℂ S X Y)
    (y₁ : SiteIdx S t₁') (y₂ : SiteIdx S t₂') (s : WordSiteIdx S Y) (x₁ : SiteIdx S t₁)
    (x₂ : SiteIdx S t₂) (r : WordSiteIdx S X) :
    siteKron f g ((y₁, (y₂, s)) : WordSiteIdx S ([t₁', t₂'] ++ Y))
        ((x₁, (x₂, r)) : WordSiteIdx S ([t₁, t₂] ++ X)) =
      f (y₁, (y₂, ())) (x₁, (x₂, ())) * g s r := rfl

/-- The inverse site append equivalence of `t :: U` keeps the head. -/
theorem siteAppendEquiv_symm_cons {S : Overlap.SiteAlphabet} (b : Fin S.types) (U X : List (Fin S.types))
    (pb : SiteIdx S b) (pr : WordSiteIdx S U) (q : WordSiteIdx S X) :
    (Overlap.siteAppendEquiv S (b :: U) X).symm ((pb, pr), q) =
      (pb, (Overlap.siteAppendEquiv S U X).symm (pr, q)) := rfl

/-- The inverse site append equivalence with the empty prefix returns the second component. -/
theorem siteAppendEquiv_symm_nil {S : Overlap.SiteAlphabet} (X : List (Fin S.types))
    (q : WordSiteIdx S X) : (Overlap.siteAppendEquiv S [] X).symm ((), q) = q := rfl

/-- `moveLeft` on a split coordinate `(u, y, w)`: it returns `(y, u w)` with the exponent `|y| |u|`. -/
theorem moveIdx_append (a : Fin np) :
    ∀ (U W : List (Fin np)) (p : WordSiteIdx (pieceSites spin parity) U)
      (y : SiteIdx (pieceSites spin parity) a) (w : WordSiteIdx (pieceSites spin parity) W),
      moveIdx a U W ((Overlap.siteAppendEquiv (pieceSites spin parity) U (a :: W)).symm (p, (y, w))) =
          (y, (Overlap.siteAppendEquiv (pieceSites spin parity) U W).symm (p, w)) ∧
        moveExp a U W ((Overlap.siteAppendEquiv (pieceSites spin parity) U (a :: W)).symm (p, (y, w))) =
          siteParity (pieceSites spin parity) y * Overlap.wordParity (pieceSites spin parity) p
  | [], W, p, y, w => by
    cases p
    exact ⟨rfl, by simp [moveExp, Overlap.wordParity]⟩
  | b :: U, W, ⟨pb, pr⟩, y, w => by
    obtain ⟨h₁, h₂⟩ := moveIdx_append a U W pr y w
    rw [siteAppendEquiv_symm_cons]
    refine ⟨?_, ?_⟩
    · simp only [moveIdx, h₁]
      rfl
    · simp only [moveExp, h₁, h₂, Overlap.wordParity]
      ring

/-- The coordinates of the word product: `E_{x} E_{y}` letter by letter, `[x_i.2 = y_i.1] E_{x_i.1 y_i.2}`,
with the Koszul sign `(-1)^{∑_{i > j} |x_i| |y_j|}`. -/
def mulVal : ∀ (U : List (Fin np)), WordSiteIdx (pieceSites spin parity) U →
    WordSiteIdx (pieceSites spin parity) U → WordSiteIdx (pieceSites spin parity) U → 𝕜
  | [], _, _, _ => 1
  | _ :: U, z, x, y =>
      (if x.1.2 = y.1.1 ∧ z.1 = (x.1.1, y.1.2) then
        sgn 𝕜 (siteParity (pieceSites spin parity) y.1 * Overlap.wordParity (pieceSites spin parity) x.2)
        else 0) * mulVal U z.2 x.2 y.2

/-- **The site matrix of the word product**: `mulVal` at the split coordinates of `U U`. -/
def wordMulMat (U : List (Fin np)) : SiteMatrix 𝕜 (pieceSites spin parity) (U ++ U) U :=
  Matrix.of fun z c => mulVal U z ((Overlap.siteAppendEquiv (pieceSites spin parity) U U) c).1
    ((Overlap.siteAppendEquiv (pieceSites spin parity) U U) c).2

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
variable {V}
variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2} {𝕜 : Type} [Field 𝕜]

/-- The parity of a basis tuple of a word. -/
def idxParity : ∀ {U : List (Fin V.pieces)}, WordIdx V.spin U → ZMod 2
  | [], _ => 0
  | a :: _, r => V.parity a r.1.val + idxParity r.2

/-- The word parity of a site index is the sum of the parities of its row and column. -/
theorem wordParity_eq_idxParity :
    ∀ {U : List (Fin V.pieces)} (y : WordSiteIdx (pieceSites V.spin V.parity) U),
      Overlap.wordParity (pieceSites V.spin V.parity) y =
        idxParity (spinorDensity.rowOf y) + idxParity (spinorDensity.colOf y)
  | [], _ => by simp [Overlap.wordParity, idxParity]
  | _ :: _, y => by
    simp only [Overlap.wordParity, idxParity, spinorDensity.rowOf, spinorDensity.colOf,
      wordParity_eq_idxParity y.2, siteParity]
    ring

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
variable {V}
variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2} {𝕜 : Type} [Field 𝕜]

/-- The parity of a site of a word is that of its row tuple plus that of its column tuple. -/
theorem wordParity_eq_spinParity :
    ∀ {U : List (Fin np)} (y : WordSiteIdx (pieceSites spin parity) U),
      Overlap.wordParity (pieceSites spin parity) y =
        Spinor.Homogeneous.spinParity parity (spinorDensity.rowOf y) +
          Spinor.Homogeneous.spinParity parity (spinorDensity.colOf y)
  | [], _ => by simp [Overlap.wordParity, Spinor.Homogeneous.spinParity]
  | _ :: _, y => by
    simp only [Overlap.wordParity, Spinor.Homogeneous.spinParity, spinorDensity.rowOf, spinorDensity.colOf,
      wordParity_eq_spinParity y.2, siteParity]
    ring

/-- **The coordinates of an operator** on the graded tensor product `S_U` of spin spaces with parities `parity`, over
any field: the coordinate at `(E_{s_1 s'_1}, …)` is `(-1)^{τ(s, s')} X(s, s')` (as for `spinorDensity`). -/
def opCoordsOf (parity : Fin np → ℕ → ZMod 2) (U : List (Fin np)) (X : Matrix (WordIdx spin U) (WordIdx spin U) 𝕜) :
    SiteMatrix 𝕜 (pieceSites spin parity) [] U :=
  Matrix.of fun y _ => sgn 𝕜 (spinorDensity.signExp y) *
    X (spinorDensity.rowOf y) (spinorDensity.colOf y)

/-- The spinor density is the operator coordinates of `ψ ψ*`. -/
theorem spinorDensity_eq_opCoordsOf (U : List (Fin np)) (ψ : Spinor spin U) :
    spinorDensity (parity := parity) U ψ = opCoordsOf parity U (Matrix.vecMulVec ψ (star ψ)) := by
  ext y u
  cases U with
  | nil => simp [spinorDensity, opCoordsOf, spinorDensity.signExp, sgn, Matrix.vecMulVec_apply,
      spinorDensity.rowOf, spinorDensity.colOf]
  | cons a U => simp [spinorDensity, opCoordsOf, Matrix.vecMulVec_apply, spinorDensity.rowOf,
      spinorDensity.colOf]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
variable {V}
variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2} {𝕜 : Type} [Field 𝕜]

/-- **The coordinates of an operator** on the graded tensor product `S_U`: the coordinate at
`(E_{s_1 s'_1}, …)` is `(-1)^{τ(s, s')} X(s, s')` (as for `spinorDensity`). -/
def opCoords (U : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    SiteMatrix ℂ (pieceSites V.spin V.parity) [] U :=
  Matrix.of fun y _ => sgn ℂ (spinorDensity.signExp y) *
    X (spinorDensity.rowOf y) (spinorDensity.colOf y)

end VerShared

namespace VerificationData
open VerShared (opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
variable {V}
variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2} {𝕜 : Type} [Field 𝕜]

/-- The coordinates of an operator at the pieces of `V` are those at their spin dimensions and parities. -/
theorem opCoords_eq_opCoordsOf (U : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    opCoords U X = opCoordsOf V.parity U X := rfl

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
variable {V}
variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2} {𝕜 : Type} [Field 𝕜]

variable (V) in
/-- The coordinate of a word of sites with given rows and columns. -/
def mkSite : ∀ {U : List (Fin V.pieces)}, WordIdx V.spin U → WordIdx V.spin U →
    Overlap.WordSiteIdx (pieceSites V.spin V.parity) U
  | [], _, _ => ()
  | _ :: _, r, c => ((r.1, c.1), mkSite r.2 c.2)

variable (V) in
/-- The row of a site built from a row and a column is the row. -/
theorem rowOf_mkSite : ∀ {U : List (Fin V.pieces)} (r c : WordIdx V.spin U),
    spinorDensity.rowOf (V.mkSite r c) = r
  | [], _, _ => rfl
  | _ :: _, r, c => by
    change (r.1, spinorDensity.rowOf (V.mkSite r.2 c.2)) = r
    rw [rowOf_mkSite]

variable (V) in
/-- The column of a site built from a row and a column is the column. -/
theorem colOf_mkSite : ∀ {U : List (Fin V.pieces)} (r c : WordIdx V.spin U),
    spinorDensity.colOf (V.mkSite r c) = c
  | [], _, _ => rfl
  | _ :: _, r, c => by
    change (c.1, spinorDensity.colOf (V.mkSite r.2 c.2)) = c
    rw [colOf_mkSite]

end VerShared

namespace VerificationData
open VerShared (colOf_mkSite opCoords rowOf_mkSite)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
variable {V}
variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2} {𝕜 : Type} [Field 𝕜]

variable (V) in
/-- **The coordinates of an operator vanish only at the zero operator**: at a word with a dead piece the operator
of a state is zero. -/
theorem eq_zero_of_opCoords_eq_zero {U : List (Fin V.pieces)} {X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ}
    (h : opCoords U X = 0) : X = 0 := by
  ext r c
  have e := congrFun (congrFun h (V.mkSite r c)) ()
  simp only [opCoords, Matrix.of_apply, rowOf_mkSite, colOf_mkSite, Matrix.zero_apply] at e
  have hs : sgn ℂ (spinorDensity.signExp (V.mkSite r c)) ≠ 0 := by
    unfold sgn
    split_ifs <;> norm_num
  exact (mul_eq_zero.1 e).resolve_left hs

/-- Summing against an indicator of a pair collapses to the diagonal. -/
theorem sum_pair_collapse {β : Type} [AddCommMonoid β] {m : ℕ} (K : Fin m × Fin m → Fin m × Fin m → β)
    (z : Fin m × Fin m) :
    ∑ x, ∑ y, (if x.2 = y.1 ∧ z = (x.1, y.2) then K x y else 0) = ∑ t, K (z.1, t) (t, z.2) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z.1 (fun i _ hi => by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    exact hi (congrArg Prod.fst h).symm) (by simp)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t (fun k _ hk => by
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    exact hk h.symm) (by simp)]
  rw [Finset.sum_eq_single z.2 (fun l _ hl => by
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    exact hl (congrArg Prod.snd h).symm) (by simp)]
  rw [ite_eq_left ⟨rfl, rfl⟩]

/-- The sign of `(A + B) W` is the product of the signs of `A W` and `B W`. -/
theorem sgn_mul_add (A B W : ZMod 2) : sgn 𝕜 ((A + B) * W) = sgn 𝕜 (A * W) * sgn 𝕜 (B * W) := by
  rw [add_mul, Overlap.Moves.sgn_add]

/-- **The graded product of coordinates** (the sign identity of `opCoords_mul`): summing the word
product of the coordinates of `F` and `G` over the split coordinates gives the coordinates of the
matrix product. -/
theorem graded_sum :
    ∀ (U : List (Fin np)) (z : WordSiteIdx (pieceSites spin parity) U)
      (F G : WordIdx spin U → WordIdx spin U → 𝕜),
      ∑ x, ∑ y, mulVal U z x y *
          (sgn 𝕜 (spinorDensity.signExp x) * F (spinorDensity.rowOf x) (spinorDensity.colOf x)) *
          (sgn 𝕜 (spinorDensity.signExp y) * G (spinorDensity.rowOf y) (spinorDensity.colOf y)) =
        sgn 𝕜 (spinorDensity.signExp z) *
          ∑ t, F (spinorDensity.rowOf z) t * G t (spinorDensity.colOf z)
  | [], z, F, G => by
    simp [mulVal, spinorDensity.signExp, sgn, spinorDensity.rowOf, spinorDensity.colOf]
  | a :: U, ⟨z₁, zr⟩, F, G => by
    have IH := graded_sum U zr
    set F' : Overlap.SiteIdx (pieceSites spin parity) a → Overlap.SiteIdx (pieceSites spin parity) a →
        WordIdx spin U → WordIdx spin U → 𝕜 := fun x₁ y₁ r c =>
      sgn 𝕜 ((siteParity (pieceSites spin parity) y₁ + parity a x₁.2.val) *
        (Spinor.Homogeneous.spinParity parity r + Spinor.Homogeneous.spinParity parity c)) *
        F (x₁.1, r) (x₁.2, c) with hF'
    set G' : Overlap.SiteIdx (pieceSites spin parity) a →
        WordIdx spin U → WordIdx spin U → 𝕜 := fun y₁ r c =>
      sgn 𝕜 (parity a y₁.2.val * (Spinor.Homogeneous.spinParity parity r +
        Spinor.Homogeneous.spinParity parity c)) * G (y₁.1, r) (y₁.2, c) with hG'
    have step : ∀ x₁ y₁ : Overlap.SiteIdx (pieceSites spin parity) a,
        ∑ r, ∑ yr, mulVal (a :: U) (z₁, zr) (x₁, r) (y₁, yr) *
          (sgn 𝕜 (spinorDensity.signExp (spin := spin) (parity := parity) (U := a :: U) (x₁, r)) *
            F (spinorDensity.rowOf (spin := spin) (parity := parity) (U := a :: U) (x₁, r))
              (spinorDensity.colOf (spin := spin) (parity := parity) (U := a :: U) (x₁, r))) *
          (sgn 𝕜 (spinorDensity.signExp (spin := spin) (parity := parity) (U := a :: U) (y₁, yr)) *
            G (spinorDensity.rowOf (spin := spin) (parity := parity) (U := a :: U) (y₁, yr))
              (spinorDensity.colOf (spin := spin) (parity := parity) (U := a :: U) (y₁, yr))) =
        if x₁.2 = y₁.1 ∧ z₁ = (x₁.1, y₁.2) then
          sgn 𝕜 (spinorDensity.signExp zr) *
            ∑ t, F' x₁ y₁ (spinorDensity.rowOf zr) t * G' y₁ t (spinorDensity.colOf zr)
        else 0 := by
      intro x₁ y₁
      rw [← IH (F' x₁ y₁) (G' y₁)]
      split_ifs with hc
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun yr _ => ?_
        simp only [mulVal, hc, and_self, ite_true, spinorDensity.signExp, spinorDensity.rowOf,
          spinorDensity.colOf, hF', hG', wordParity_eq_spinParity, Overlap.Moves.sgn_add, sgn_mul_add]
        ring
      · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun yr _ => ?_
        simp [mulVal, hc]
    have key : ∀ (A B R T C E : ZMod 2) (f g : 𝕜),
        sgn 𝕜 E * (sgn 𝕜 ((A + B + A) * (R + T)) * f * (sgn 𝕜 (B * (T + C)) * g)) =
          sgn 𝕜 (B * (R + C) + E) * (f * g) := by
      intro A B R T C E f g
      have h : (A + B + A) * (R + T) + B * (T + C) = B * (R + C) := by
        revert A B R T C
        decide
      rw [← h, Overlap.Moves.sgn_add, Overlap.Moves.sgn_add]
      ring
    rw [sum_wordSiteIdx_cons]
    conv_lhs => enter [2, x₁, 2, r]; rw [sum_wordSiteIdx_cons]
    conv_lhs => enter [2, x₁]; rw [Finset.sum_comm]
    conv_lhs => enter [2, x₁, 2, y₁]; rw [step x₁ y₁]
    rw [sum_pair_collapse (fun x₁ y₁ => sgn 𝕜 (spinorDensity.signExp zr) *
      ∑ t, F' x₁ y₁ (spinorDensity.rowOf zr) t * G' y₁ t (spinorDensity.colOf zr)) z₁]
    rw [show (∑ t : WordIdx spin (a :: U),
        F (spinorDensity.rowOf (spin := spin) (parity := parity) (U := a :: U) (z₁, zr)) t *
          G t (spinorDensity.colOf (spin := spin) (parity := parity) (U := a :: U) (z₁, zr))) =
        ∑ t₁, ∑ tr, F (spinorDensity.rowOf (spin := spin) (parity := parity) (U := a :: U) (z₁, zr))
          (t₁, tr) * G (t₁, tr) (spinorDensity.colOf (spin := spin) (parity := parity) (U := a :: U)
            (z₁, zr)) from Fintype.sum_prod_type _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tr _ => ?_
    simp only [hF', hG', spinorDensity.signExp, spinorDensity.rowOf, spinorDensity.colOf, siteParity,
      wordParity_eq_spinParity]
    exact key _ _ _ _ _ _ _ _

/-- **Operator coordinates are multiplicative at any spin dimensions and parities**: the word product site matrix
carries the coordinates of `X` and `Y` to those of `X Y`. -/
theorem opCoordsOf_mul (U : List (Fin np)) (X Y : Matrix (WordIdx spin U) (WordIdx spin U) 𝕜) :
    (wordMulMat (spin := spin) (parity := parity) U : SiteMatrix 𝕜 (pieceSites spin parity) (U ++ U) U) *
        siteKron (opCoordsOf parity U X) (opCoordsOf parity U Y) =
      opCoordsOf parity U (X * Y) := by
  ext z u
  rw [Matrix.mul_apply]
  rw [← (Overlap.siteAppendEquiv (pieceSites spin parity) U U).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [siteKron, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, wordMulMat,
    Matrix.of_apply]
  conv_lhs => enter [2, x, 2, y]; rw [← mul_assoc]; simp only [opCoordsOf, Matrix.of_apply]
  refine (graded_sum U z (fun r c => X r c) (fun r c => Y r c)).trans ?_
  simp only [opCoordsOf, Matrix.of_apply, Matrix.mul_apply]

/-- The coordinates of the word product along a ring map are those over the target. -/
theorem ringHom_mulVal {𝕜' : Type} [Field 𝕜'] {F : Type} [FunLike F 𝕜 𝕜'] [RingHomClass F 𝕜 𝕜'] (f : F) :
    ∀ (U : List (Fin np)) (z x y : WordSiteIdx (pieceSites spin parity) U), f (mulVal U z x y) = mulVal U z x y
  | [], _, _, _ => by simp [mulVal]
  | _ :: U, z, x, y => by
    simp only [mulVal, map_mul, ringHom_mulVal f U]
    split_ifs <;> simp [ringHom_sgn]

/-- The word product site matrix along a ring map is the one over the target. -/
theorem map_wordMulMat_ringHom {𝕜' : Type} [Field 𝕜'] {F : Type} [FunLike F 𝕜 𝕜'] [RingHomClass F 𝕜 𝕜'] (f : F)
    (U : List (Fin np)) :
    (wordMulMat (𝕜 := 𝕜) (spin := spin) (parity := parity) U).map f = wordMulMat U := by
  ext z c
  simp only [wordMulMat, Matrix.map_apply, Matrix.of_apply, ringHom_mulVal]

end VerificationData

/-! ## Site coordinates from basis tuples, and the operator of a state -/

section Coords

variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2} {𝕜 : Type} [Field 𝕜]

/-- The square of a sign is one. -/
theorem sgn_mul_self_one (e : ZMod 2) : sgn 𝕜 e * sgn 𝕜 e = 1 :=
  SymPlGH.Evaluation.Odd.Overlap.sgn_mul_self_eq_one e

/-- The site coordinate `(E_{s_1 s'_1}, …)` of two basis tuples of a word of pieces. -/
def siteIdx : ∀ {U : List (Fin np)}, WordIdx spin U → WordIdx spin U → WordSiteIdx (pieceSites spin parity) U
  | [], _, _ => ()
  | _ :: _, s, s' => ((s.1, s'.1), siteIdx s.2 s'.2)

/-- The row of a site built from two indices is the first. -/
theorem rowOf_siteIdx : ∀ {U : List (Fin np)} (s s' : WordIdx spin U),
    spinorDensity.rowOf (siteIdx (parity := parity) s s') = s
  | [], _, _ => rfl
  | _ :: _, s, s' => by
    simp only [siteIdx, spinorDensity.rowOf]
    rw [rowOf_siteIdx s.2 s'.2]

/-- The column of a site built from two indices is the second. -/
theorem colOf_siteIdx : ∀ {U : List (Fin np)} (s s' : WordIdx spin U),
    spinorDensity.colOf (siteIdx (parity := parity) s s') = s'
  | [], _, _ => rfl
  | _ :: _, s, s' => by
    simp only [siteIdx, spinorDensity.colOf]
    rw [colOf_siteIdx s.2 s'.2]

/-- The site built from the row and column of a site index is the index. -/
theorem siteIdx_rowOf_colOf : ∀ {U : List (Fin np)} (y : WordSiteIdx (pieceSites spin parity) U),
    siteIdx (parity := parity) (spinorDensity.rowOf y) (spinorDensity.colOf y) = y
  | [], _ => rfl
  | _ :: _, y => by
    simp only [spinorDensity.rowOf, spinorDensity.colOf, siteIdx]
    rw [siteIdx_rowOf_colOf y.2]

/-- The site coordinates of a word are its pairs of basis tuples. -/
def siteIdxEquiv (U : List (Fin np)) :
    WordSiteIdx (pieceSites spin parity) U ≃ WordIdx spin U × WordIdx spin U where
  toFun y := (spinorDensity.rowOf y, spinorDensity.colOf y)
  invFun sc := siteIdx sc.1 sc.2
  left_inv y := siteIdx_rowOf_colOf y
  right_inv sc := Prod.ext (rowOf_siteIdx sc.1 sc.2) (colOf_siteIdx sc.1 sc.2)

/-- The diagonal site coordinates are even. -/
theorem wordParity_siteIdx_diag : ∀ {U : List (Fin np)} (s : WordIdx spin U),
    Overlap.wordParity (pieceSites spin parity) (siteIdx (parity := parity) s s) = 0
  | [], _ => rfl
  | _ :: _, s => by
    simp only [siteIdx, Overlap.wordParity, siteParity, wordParity_siteIdx_diag s.2, add_zero]
    generalize parity _ _ = e
    revert e; decide

/-- The diagonal site coordinates have no Koszul sign. -/
theorem signExp_siteIdx_diag : ∀ {U : List (Fin np)} (s : WordIdx spin U),
    spinorDensity.signExp (siteIdx (parity := parity) s s) = 0
  | [], _ => rfl
  | _ :: _, s => by
    simp only [siteIdx, spinorDensity.signExp, wordParity_siteIdx_diag s.2, signExp_siteIdx_diag s.2, mul_zero,
      add_zero]

/-- The operator of a state: the inverse of `opCoords`. -/
def opOf (U : List (Fin np)) (M : SiteMatrix 𝕜 (pieceSites spin parity) [] U) :
    Matrix (WordIdx spin U) (WordIdx spin U) 𝕜 :=
  fun s s' => sgn 𝕜 (spinorDensity.signExp (siteIdx (parity := parity) s s')) * M (siteIdx s s') ()

/-- The operator coordinates of the operator of `M` are `M`. -/
theorem opCoordsOf_opOf (U : List (Fin np)) (M : SiteMatrix 𝕜 (pieceSites spin parity) [] U) :
    VerificationData.opCoordsOf parity U (opOf U M) = M := by
  ext y u
  unfold VerificationData.opCoordsOf opOf
  rw [Matrix.of_apply, siteIdx_rowOf_colOf, ← mul_assoc, sgn_mul_self_one, one_mul]

/-- The operator of the operator coordinates of `X` is `X`. -/
theorem opOf_opCoordsOf (U : List (Fin np)) (X : Matrix (WordIdx spin U) (WordIdx spin U) 𝕜) :
    opOf U (VerificationData.opCoordsOf parity U X) = X := by
  ext s s'
  unfold VerificationData.opCoordsOf opOf
  rw [Matrix.of_apply, rowOf_siteIdx, colOf_siteIdx, ← mul_assoc, sgn_mul_self_one, one_mul]

/-- **The operator of a word product is the product of the operators.** -/
theorem opOf_wordMulMat_mul (U : List (Fin np)) (A B : SiteMatrix 𝕜 (pieceSites spin parity) [] U) :
    opOf U ((VerificationData.wordMulMat (spin := spin) (parity := parity) U :
      SiteMatrix 𝕜 (pieceSites spin parity) (U ++ U) U) * siteKron A B) = opOf U A * opOf U B := by
  have hA := opCoordsOf_opOf (parity := parity) U A
  have hB := opCoordsOf_opOf (parity := parity) U B
  calc opOf U ((VerificationData.wordMulMat (spin := spin) (parity := parity) U :
        SiteMatrix 𝕜 (pieceSites spin parity) (U ++ U) U) * siteKron A B)
      = opOf U ((VerificationData.wordMulMat (spin := spin) (parity := parity) U :
          SiteMatrix 𝕜 (pieceSites spin parity) (U ++ U) U) *
          siteKron (VerificationData.opCoordsOf parity U (opOf U A))
            (VerificationData.opCoordsOf parity U (opOf U B))) := by rw [hA, hB]
    _ = opOf U (VerificationData.opCoordsOf parity U (opOf U A * opOf U B)) := by
        rw [VerificationData.opCoordsOf_mul]
    _ = opOf U A * opOf U B := opOf_opCoordsOf U _

/-- The operator of a state along a ring map is the operator of its image. -/
theorem map_opOf_ringHom {𝕜' : Type} [Field 𝕜'] {F : Type} [FunLike F 𝕜 𝕜'] [RingHomClass F 𝕜 𝕜'] (f : F)
    (U : List (Fin np)) (M : SiteMatrix 𝕜 (pieceSites spin parity) [] U) : (opOf U M).map f = opOf U (M.map f) := by
  ext s s'
  simp only [opOf, Matrix.map_apply, map_mul, ringHom_sgn]

/-- The operator of an even state preserves the parity of the basis tuples. -/
theorem opOf_even {U : List (Fin np)} {M : SiteMatrix ℂ (pieceSites spin parity) [] U} (hM : SiteEven M)
    (s s' : WordIdx spin U) (h : opOf U M s s' ≠ 0) :
    Spinor.Homogeneous.spinParity parity s = Spinor.Homogeneous.spinParity parity s' := by
  have hM' : M (siteIdx (parity := parity) s s') () ≠ 0 := fun h0 => h (by simp [opOf, h0])
  have hpar : Overlap.wordParity (pieceSites spin parity) (siteIdx (parity := parity) s s') = 0 := hM _ _ hM'
  rw [VerificationData.wordParity_eq_spinParity, rowOf_siteIdx, colOf_siteIdx] at hpar
  generalize Spinor.Homogeneous.spinParity parity s = a at hpar ⊢
  generalize Spinor.Homogeneous.spinParity parity s' = b at hpar ⊢
  revert a b; decide

end Coords

end SymPlGH.Evaluation.Odd.Record
