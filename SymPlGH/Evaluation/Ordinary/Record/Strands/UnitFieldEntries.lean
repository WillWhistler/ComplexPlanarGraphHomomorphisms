module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitEntries

/-!
# The entries of the field atoms and of the split, cup, cap and edge of odd letters

See Lemma 17.27. A configured letter joins two real strand coordinates with the
entry of its matrix at their indices exactly when it is admissible and the coordinates sit at its transitions
(`cfgL_crd`). So the labelled strand matrix of a role atom at real strand coordinates is the product of the entries of
its letters at the indices of the coordinates, exactly when every strand sits at the transitions of its letter, and zero
elsewhere: for the field insertion (`evenField_atomMatAt`), the odd field (`oddField_atomMatAt`), the odd leaf
(`oddLeaf_atomMatAt`), the cup and the cap of two odd letters (`cup_atomMatAt`, `cap_atomMatAt`), the split of `X` and
of `Xᵛ` alike (`split_atomMatAt`) and the edge (`edge_atomMatAt`, with the signs of its five crossings).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Letters

variable {G : Type} [_root_.Group G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K]

omit [_root_.Group G] [NeZero sd] in
/-- **A configured letter at two real strand coordinates** is the entry of its matrix at their indices exactly when it
is admissible and the coordinates sit at its transitions. -/
theorem cfgL_crd (ok : Prop) [Decidable ok] (g' g : G) (M : Matrix (Fin n) (Fin n) K) (h' h : G) (i' i : Fin n) :
    cfgL crd ok g' g M (crd (h', i')) (crd (h, i)) = if ok ∧ h' = g' ∧ h = g then M i' i else 0 := by
  unfold cfgL
  by_cases hok : ok
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hok), gradedL_crd]
    unfold moveL
    by_cases hg : h' = g' ∧ h = g
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hg), ite_eq_left_of_eq_true _ _ (eq_true ⟨hok, hg⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg),
        ite_eq_right_of_eq_false _ _ (eq_false fun e => hg e.2), Matrix.zero_apply]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hok), ite_eq_right_of_eq_false _ _ (eq_false fun e => hok e.1),
      Matrix.zero_apply]

omit [DecidableEq G] in
/-- A product of three entries on conditions is the product on the conjunction. -/
theorem ite_mul_three {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] (a b c : K) :
    ((if A then a else 0) * (if B then b else 0) * if C then c else 0) = if A ∧ B ∧ C then a * b * c else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

omit [DecidableEq G] in
/-- A product of four entries on conditions is the product on the conjunction. -/
theorem ite_mul_four {A B C E : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable E] (a b c e : K) :
    ((if A then a else 0) * (if B then b else 0) * (if C then c else 0) * if E then e else 0) =
      if A ∧ B ∧ C ∧ E then a * b * c * e else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hE : E <;> simp [hA, hB, hC, hE]

omit [DecidableEq G] in
/-- A product of five entries on conditions is the product on the conjunction. -/
theorem ite_mul_five {A B C E F : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable E] [Decidable F]
    (a b c e f : K) :
    ((if A then a else 0) * (if B then b else 0) * (if C then c else 0) * (if E then e else 0) * if F then f else 0) =
      if A ∧ B ∧ C ∧ E ∧ F then a * b * c * e * f else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hE : E <;> by_cases hF : F <;>
    simp [hA, hB, hC, hE, hF]

variable (par : Fin sd → ZMod 2)

omit [_root_.Group G] [DecidableEq G] in
/-- **The kernel of an edge**: the row and column strands exchange places past the centre and unit strands, with the
signs of the five crossings, then one letter on every strand. -/
theorem kern_edge_apply (Mr Mm Mu Mc : Matrix (Fin sd) (Fin sd) K) (y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃ : Fin sd) :
    kern par [.cross 0, .cross 1, .cross 2, .cross 1, .cross 0, .mat 0 Mr, .mat 1 Mm, .mat 2 Mu, .mat 3 Mc]
        [y₀, y₁, y₂, y₃] [x₀, x₁, x₂, x₃] =
      bitSign (K := K) (par x₃ * par x₁) * bitSign (K := K) (par x₃ * par x₂) *
        bitSign (K := K) (par x₃ * par x₀) * bitSign (K := K) (par x₂ * par x₀) *
        bitSign (K := K) (par x₁ * par x₀) * (Mr y₀ x₃ * Mm y₁ x₁ * Mu y₂ x₂ * Mc y₃ x₀) := by
  simp only [kern, run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [at', swapAt, ite_and, mul_ite, Finset.sum_ite_eq']
  ring

end Letters

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- The letter of a slot at the configuration of a tuple of tags and references, at a label. -/
abbrev frCfg {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (s : Slot N T.letters T.signature.coupons) (l : J₀) :
    Matrix (Fin n) (Fin n) Lp.K :=
  frL s (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
    (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l

/-- **The entries of a field insertion**: at real strand coordinates the labelled strand matrix is the product of the
entries of its letters exactly when the line strands sit at the unit transition and the strands of `A` at the
transitions of the configuration. -/
theorem evenField_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
    (h₀ h₁ k₀ k₁ k₂ k₃ : G) (j₀ j₁ i₀ i₁ i₂ i₃ : Fin n)
    (hy : toListS (sOf ρ) _ y = [crd (h₀, j₀), crd (h₁, j₁)])
    (hx : toListS (sOf ρ) _ x = [crd (k₀, i₀), crd (k₁, i₁), crd (k₂, i₂), crd (k₃, i₃)]) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) y x =
      if (k₁ = 1 ∧ k₀ = 1) ∧
          (h₀ = (cfgTr tagTr t refs).2.1 ∧ k₂ = (cfgTr tagTr t refs).1) ∧
          (h₁ = (cfgTr tagTr t refs).2.1 ∧ k₃ = (cfgTr tagTr t refs).1) then
        frCfg frL t refs (.even r 0) l i₁ i₀ * frCfg frL t refs (.even r 1) l j₀ i₂ *
          frCfg frL t refs (.even r 2) l j₁ i₃
      else 0 := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.evenField r) t refs l y x, hy,
    hx]
  unfold roleProgAt
  rw [progMoves_evenField]
  simp only [evenFieldT, List.map_cons, List.map_nil, TMove.toMove]
  rw [kern_evenField_apply, cfgL_crd, cfgL_crd, cfgL_crd, ite_mul_three]
  exact if_congr (by simp only [true_and]) rfl rfl

/-- **The entries of an odd field**: the field insertion, with the cup of the two inner strands of the output at the
transition of the configuration. -/
theorem oddField_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (o : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (g : G × G × G) (hg : cfgTrX tagTr lineR trXL (.oddF r o) t refs l = g)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r o)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r o)))))
    (h₀ h₁ h₂ h₃ k₀ k₁ k₂ k₃ : G) (j₀ j₁ j₂ j₃ i₀ i₁ i₂ i₃ : Fin n)
    (hy : toListS (sOf ρ) _ y = [crd (h₀, j₀), crd (h₁, j₁), crd (h₂, j₂), crd (h₃, j₃)])
    (hx : toListS (sOf ρ) _ x = [crd (k₀, i₀), crd (k₁, i₁), crd (k₂, i₂), crd (k₃, i₃)]) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.oddField r o)), refs) y x =
      if (k₁ = 1 ∧ k₀ = 1) ∧
          (h₀ = g.2.1 ∧ k₂ = g.1) ∧
          (h₃ = g.2.1 ∧ k₃ = g.1) ∧
          (h₂ = g.2.1 ∧ h₁ = g.2.1) then
        frCfg frL t refs (.oddF r o 0) l i₁ i₀ * frCfg frL t refs (.oddF r o 1) l j₀ i₂ *
          frCfg frL t refs (.oddF r o 2) l j₃ i₃ * frCfg frL t refs (.oddF r o 3) l j₂ j₁
      else 0 := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.oddField r o) t refs l y x, hy,
    hx]
  unfold roleProgAt
  rw [progMoves_oddField, show xTrs tagTr lineR trXL l (.oddF r o) (refConfig (List.ofFn t, List.ofFn t) refs) = g
    from hg]
  simp only [oddFieldT, List.map_cons, List.map_nil, TMove.toMove]
  rw [kern_oddField_apply, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, ite_mul_four]
  exact if_congr (by simp only [true_and]) rfl rfl

/-- **The entries of an odd leaf**: the cap of the line strands, of the two inner strands of the odd letter and of
its row and column, each at its transitions. -/
theorem oddLeaf_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (o : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (g : G × G × G) (hg : cfgTrX tagTr lineR trXL (.leaf r o) t refs l = g)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o)))))
    (k₀ k₁ k₂ k₃ k₄ k₅ : G) (i₀ i₁ i₂ i₃ i₄ i₅ : Fin n)
    (hy : toListS (sOf ρ) _ y = [])
    (hx : toListS (sOf ρ) _ x =
      [crd (k₀, i₀), crd (k₁, i₁), crd (k₂, i₂), crd (k₃, i₃), crd (k₄, i₄), crd (k₅, i₅)]) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o)), refs) y x =
      if (k₁ = 1 ∧ k₀ = 1) ∧
          (k₄ = g.1 ∧ k₃ = g.1) ∧
          (k₅ = g.1 ∧ k₂ = g.1) then
        frCfg frL t refs (.leaf r o 0) l i₁ i₀ * frCfg frL t refs (.leaf r o 1) l i₄ i₃ *
          frCfg frL t refs (.leaf r o 2) l i₅ i₂
      else 0 := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.oddLeaf r o) t refs l y x, hy,
    hx]
  unfold roleProgAt
  rw [progMoves_oddLeaf, show xTrs tagTr lineR trXL l (.leaf r o) (refConfig (List.ofFn t, List.ofFn t) refs) = g
    from hg]
  simp only [oddLeafT, List.map_cons, List.map_nil, TMove.toMove]
  rw [kern_oddLeaf_apply, cfgL_crd, cfgL_crd, cfgL_crd, ite_mul_three]
  exact if_congr (by simp only [true_and]) rfl rfl

/-- **The entries of a cup of two odd letters**: the row of `A` goes to the row of the first odd
letter and its column to the column of the second, and the three nested cups join the centre, unit and column of the
first letter with the column, unit and centre of the second, each at the transitions of the configuration. -/
theorem cup_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) (o : Bool) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (g : G × G × G) (hg : cfgTrX tagTr lineR trXL (.cup o) t refs l = g)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup o)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup o)))))
    (h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ k₀ k₁ : G) (j₀ j₁ j₂ j₃ j₄ j₅ j₆ j₇ i₀ i₁ : Fin n)
    (hy : toListS (sOf ρ) _ y = [crd (h₀, j₀), crd (h₁, j₁), crd (h₂, j₂), crd (h₃, j₃), crd (h₄, j₄),
      crd (h₅, j₅), crd (h₆, j₆), crd (h₇, j₇)])
    (hx : toListS (sOf ρ) _ x = [crd (k₀, i₀), crd (k₁, i₁)]) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.cup o)), refs) y x =
      if (h₀ = g.2.1 ∧ k₀ = g.1) ∧
          (h₇ = g.2.2 ∧ k₁ = g.1) ∧
          (h₆ = g.2.2 ∧ h₁ = g.2.1) ∧
          (h₅ = g.2.2 ∧ h₂ = g.2.1) ∧
          (h₄ = g.2.2 ∧ h₃ = g.2.1) then
        frCfg frL t refs (.cup o 0) l j₀ i₀ * frCfg frL t refs (.cup o 1) l j₇ i₁ *
          frCfg frL t refs (.cup o 2) l j₆ j₁ * frCfg frL t refs (.cup o 3) l j₅ j₂ *
          frCfg frL t refs (.cup o 4) l j₄ j₃
      else 0 := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.cup o) t refs l y x, hy, hx]
  unfold roleProgAt
  rw [progMoves_cup, show xTrs tagTr lineR trXL l (.cup o) (refConfig (List.ofFn t, List.ofFn t) refs) = g
    from hg]
  simp only [cupT, List.map_cons, List.map_nil, TMove.toMove]
  rw [kern_cupX_apply, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, ite_mul_five]
  exact if_congr (by tauto) rfl rfl

/-- **The entries of a cap of two odd letters**: the four nested caps join the row, centre, unit and
column of the first letter with the column, unit, centre and row of the second, each at the transitions of the
configuration. -/
theorem cap_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) (o : Bool) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (g : G × G × G) (hg : cfgTrX tagTr lineR trXL (.cap o) t refs l = g)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap o)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap o)))))
    (k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇ : G) (i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ : Fin n)
    (hy : toListS (sOf ρ) _ y = [])
    (hx : toListS (sOf ρ) _ x = [crd (k₀, i₀), crd (k₁, i₁), crd (k₂, i₂), crd (k₃, i₃), crd (k₄, i₄),
      crd (k₅, i₅), crd (k₆, i₆), crd (k₇, i₇)]) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.cap o)), refs) y x =
      if (k₇ = g.2.1 ∧ k₀ = g.1) ∧
          (k₆ = g.2.1 ∧ k₁ = g.1) ∧
          (k₅ = g.2.1 ∧ k₂ = g.1) ∧
          (k₄ = g.2.1 ∧ k₃ = g.1) then
        frCfg frL t refs (.cap o 3) l i₇ i₀ * frCfg frL t refs (.cap o 2) l i₆ i₁ *
          frCfg frL t refs (.cap o 1) l i₅ i₂ * frCfg frL t refs (.cap o 0) l i₄ i₃
      else 0 := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.cap o) t refs l y x, hy, hx]
  unfold roleProgAt
  rw [progMoves_cap, show xTrs tagTr lineR trXL l (.cap o) (refConfig (List.ofFn t, List.ofFn t) refs) = g
    from hg]
  simp only [capT, List.map_cons, List.map_nil, TMove.toMove]
  rw [kern_capX_apply, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, ite_mul_four]
  exact if_congr (by tauto) rfl rfl

/-- **The entries of a split**, of `X` or of `Xᵛ`: the row, centre and unit of the input go to the first output
letter and its column to the column of `A`, and the cup joins the column of the first output with the row of `A`,
each at the transitions of the configuration. -/
theorem split_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) (o : Bool) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (g : G × G × G) (hg : cfgTrX tagTr lineR trXL (.split o) t refs l = g)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split o)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split o)))))
    (h₀ h₁ h₂ h₃ h₄ h₅ k₀ k₁ k₂ k₃ : G) (j₀ j₁ j₂ j₃ j₄ j₅ i₀ i₁ i₂ i₃ : Fin n)
    (hy : toListS (sOf ρ) _ y = [crd (h₀, j₀), crd (h₁, j₁), crd (h₂, j₂), crd (h₃, j₃), crd (h₄, j₄),
      crd (h₅, j₅)])
    (hx : toListS (sOf ρ) _ x = [crd (k₀, i₀), crd (k₁, i₁), crd (k₂, i₂), crd (k₃, i₃)]) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.split o)), refs) y x =
      if (h₀ = g.2.1 ∧ k₀ = g.1) ∧
          (h₁ = g.2.1 ∧ k₁ = g.1) ∧
          (h₂ = g.2.1 ∧ k₂ = g.1) ∧
          (h₅ = g.2.2 ∧ k₃ = g.1) ∧
          (h₄ = g.2.2 ∧ h₃ = g.2.1) then
        frCfg frL t refs (.split o 0) l j₀ i₀ * frCfg frL t refs (.split o 1) l j₁ i₁ *
          frCfg frL t refs (.split o 2) l j₂ i₂ * frCfg frL t refs (.split o 3) l j₅ i₃ *
          frCfg frL t refs (.split o 4) l j₄ j₃
      else 0 := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.split o) t refs l y x, hy, hx]
  unfold roleProgAt
  rw [progMoves_split, show xTrs tagTr lineR trXL l (.split o) (refConfig (List.ofFn t, List.ofFn t) refs) = g
    from hg]
  simp only [splitT, List.map_cons, List.map_nil, TMove.toMove]
  rw [kern_split_apply, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, ite_mul_five]
  exact if_congr (by tauto) rfl rfl

/-- **The entries of an edge**: the row and column of the input exchange places past the centre and
unit with the signs of the five crossings, then each strand goes through its letter at the transitions of the
configuration. -/
theorem edge_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) (o : Bool) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (g : G × G × G) (hg : cfgTrX tagTr lineR trXL (.edge o) t refs l = g)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge o)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge o)))))
    (h₀ h₁ h₂ h₃ k₀ k₁ k₂ k₃ : G) (j₀ j₁ j₂ j₃ i₀ i₁ i₂ i₃ : Fin n)
    (hy : toListS (sOf ρ) _ y = [crd (h₀, j₀), crd (h₁, j₁), crd (h₂, j₂), crd (h₃, j₃)])
    (hx : toListS (sOf ρ) _ x = [crd (k₀, i₀), crd (k₁, i₁), crd (k₂, i₂), crd (k₃, i₃)]) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.edge o)), refs) y x =
      bitSign (K := Lp.K) (par (crd (k₃, i₃)) * par (crd (k₁, i₁))) *
        bitSign (K := Lp.K) (par (crd (k₃, i₃)) * par (crd (k₂, i₂))) *
        bitSign (K := Lp.K) (par (crd (k₃, i₃)) * par (crd (k₀, i₀))) *
        bitSign (K := Lp.K) (par (crd (k₂, i₂)) * par (crd (k₀, i₀))) *
        bitSign (K := Lp.K) (par (crd (k₁, i₁)) * par (crd (k₀, i₀))) *
        if (h₀ = g.2.1 ∧ k₃ = g.1) ∧
            (h₁ = g.2.1 ∧ k₁ = g.1) ∧
            (h₂ = g.2.1 ∧ k₂ = g.1) ∧
            (h₃ = g.2.1 ∧ k₀ = g.1) then
          frCfg frL t refs (.edge o 0) l j₀ i₃ * frCfg frL t refs (.edge o 1) l j₁ i₁ *
            frCfg frL t refs (.edge o 2) l j₂ i₂ * frCfg frL t refs (.edge o 3) l j₃ i₀
        else 0 := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.edge o) t refs l y x, hy, hx]
  unfold roleProgAt
  rw [progMoves_edge, show xTrs tagTr lineR trXL l (.edge o) (refConfig (List.ofFn t, List.ofFn t) refs) = g
    from hg]
  simp only [edgeT, List.map_cons, List.map_nil, TMove.toMove]
  rw [kern_edge_apply, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, ite_mul_four]
  exact congrArg _ (if_congr (by tauto) rfl rfl)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
