module

public import SymPlGH.Paper.Section14PlusDiscFamilyCarryCapMatrix
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue

/-!
# Passing a cap identity to prescribed reader codes

At an untwisted cap, each labelled lift is the typed term on the corresponding
coordinates. The diagonal law thus holds for their sum and identifies the two
single-reader prescriptions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (B : H → Matrix R.Reg R.Reg L.K) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

local notation "𝐃" => partDen R laws T.dim T.σ (T.passage laws) mat B (T.liftedReader readers hreaders) code hr
local notation "𝐋" => denReadL R laws T.dim T.σ (T.passage laws) (T.liftedReader readers hreaders)
local notation "𝐑" => denReadR R laws T.dim T.σ (T.passage laws) (T.liftedReader readers hreaders)
local notation "𝐣" => partTerm code hr (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
  (fun t g => R.conjResolution (B t) g) (T.liftedReader readers hreaders)

/-- The typed expression vanishes on every off-diagonal selection of its two inputs. -/
def capKills (u v : List (Fin R.letters)) (e : Expr R.signature u v) : Prop :=
  ∀ ℓ, R.ConsistentNode laws e ℓ → ∀ i j : ℕ, i ≠ j →
    R.unitOf laws e ℓ * R.selAt laws u (fun k => if k = 0 then i else j) = 0

/-- The cap's diagonal law passes to a partial sum at every untwisted lift. -/
theorem partDen_cap_kill (hB : B 1 = 1) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (hu : Expr.Untwisted T.σ e) (hk : capKills laws _ _ (LiftedLetters.typedImage I ρ e hu))
    (c : ℕ → Option (Fin d)) (i j : ℕ) (hij : i ≠ j) :
    𝐃 ρ e c * T.selAtL laws u (leftLift T.σ u ρ) (fun k => if k = 0 then i else j) = 0 := by
  unfold partDen partTerm
  rw [atUnit_sum, Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro ℓ _
  split_ifs
  · change R.liftUnitOf laws T.dim T.σ (T.passage laws) mat B readers (T.liftedReader readers hreaders)
      ρ e ℓ * _ = 0
    rw [LiftedLetters.liftUnitOf_typedImage I laws readers hreaders B hB ρ e hu ℓ]
    let uE := (Equiv.refl R.Reg).prodCongr (T.wordEquiv u (leftLift T.σ u ρ)).symm
    let vE := (Equiv.refl R.Reg).prodCongr (T.wordEquiv v (leftLift T.σ v ρ)).symm
    let g := LiftedLetters.typedImage I ρ e hu
    let lab := LiftedLetters.typedLabel I readers hreaders ρ e hu ℓ
    change (R.unitOf laws g lab).submatrix vE uE *
      (R.selAt laws (T.word u (leftLift T.σ u ρ)) (fun k => if k = 0 then i else j)).submatrix uE uE = 0
    rw [Matrix.submatrix_mul_equiv]
    by_cases hc : R.ConsistentNode laws g lab
    · rw [hk lab hc i j hij]
      rfl
    · unfold unitOf
      rw [R.term_eq_zero_of_not_consistentNode laws _ _ hc]
      ext x y
      simp [atUnit, Matrix.mul_apply]
  · ext x y
    simp [atUnit, Matrix.mul_apply]

private theorem capArms {u v : List (Fin n)} (f : Expr S u v)
    (k : ℕ) (hk : k < Expr.arity f) (i : Fin d) :
    cArmL f (fun c => if c = k + 1 then some i else none) = (fun c => if c = k then some i else none) ∧
    cArmR f (fun c => if c = k + 1 then some i else none) = (fun _ => none) := by
  constructor
  · funext c
    simp only [cArmL]
    split_ifs <;> first | rfl | omega
  · funext c
    simp only [cArmR]
    rw [ite_eq_right (by omega)]

/-- The lifted reader mate identity, as a statement about prescribed codes. -/
theorem partTerm_cap_of_mates (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (ρ : H) (a b : Fin n) (e : Expr S ([a] ++ [b]) []) (i : Fin (readers a)) (j : Fin (readers b))
    (hm : 𝐃 ρ e (fun _ => none) * 𝐑 ρ [a] b j = 𝐃 ρ e (fun _ => none) * 𝐋 ρ [b] a i) :
    𝐣 ρ (Expr.comp (Expr.tensor (Expr.id [a]) (Expr.read b)) e)
        (fun c => if c = 4 then some (Expr.readerLetter hr j) else none) =
      𝐣 ρ (Expr.comp (Expr.tensor (Expr.read a) (Expr.id [b])) e)
        (fun c => if c = 3 then some (Expr.readerLetter hr i) else none) := by
  let f := Expr.tensor (S := S) (Expr.id [a]) (Expr.read b)
  let g := Expr.tensor (S := S) (Expr.read a) (Expr.id [b])
  have hf := capArms f 3 (by change 3 < 4; decide) (Expr.readerLetter hr j)
  have hg := capArms g 2 (by change 2 < 4; decide) (Expr.readerLetter hr i)
  have cr := T.liftedReader_sum laws readers hreaders
  rw [partTerm_eq_leftExtend, partTerm_eq_leftExtend]
  congr 1
  rw [partDen_comp R laws T.dim T.σ (T.passage laws) mat B _ code hr complete ρ f e _ rfl,
    partDen_comp R laws T.dim T.σ (T.passage laws) mat B _ code hr complete ρ g e _ rfl]
  change 𝐃 ρ e (cArmR f (fun c => if c = 3 + 1 then some (Expr.readerLetter hr j) else none)) *
      𝐃 ρ f (cArmL f (fun c => if c = 3 + 1 then some (Expr.readerLetter hr j) else none)) =
    𝐃 ρ e (cArmR g (fun c => if c = 2 + 1 then some (Expr.readerLetter hr i) else none)) *
      𝐃 ρ g (cArmL g (fun c => if c = 2 + 1 then some (Expr.readerLetter hr i) else none))
  rw [hf.1, hf.2, hg.1, hg.2]
  unfold f g
  rw [partDen_tensor_readR R laws T.dim T.σ (T.passage laws) mat B _ code hr complete cr,
    partDen_tensor_readL R laws T.dim T.σ (T.passage laws) mat B _ code hr complete cr]
  exact hm

/-- A diagonal typed cap carries a single prescribed reader from one side to the other. -/
theorem partTerm_cap_of_typed (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1) (hB : B 1 = 1)
    (ρ : H) (a b : Fin n) (e : Expr S ([a] ++ [b]) []) (hu : Expr.Untwisted T.σ e)
    (hk : capKills laws _ _ (LiftedLetters.typedImage I ρ e hu))
    (i : Fin (readers a)) (j : Fin (readers b)) (hij : i.val = j.val) :
    𝐣 ρ (Expr.comp (Expr.tensor (Expr.id [a]) (Expr.read b)) e)
        (fun c => if c = 4 then some (Expr.readerLetter hr j) else none) =
      𝐣 ρ (Expr.comp (Expr.tensor (Expr.read a) (Expr.id [b])) e)
        (fun c => if c = 3 then some (Expr.readerLetter hr i) else none) :=
  partTerm_cap_of_mates laws hreaders B code hr complete ρ a b e i j
    (denRead_mates laws T hreaders ρ a b _ (partDen_cap_kill laws I hreaders B code hr hB ρ e hu hk _) i j hij)

end SymPlGH.Paper.Section14Record
