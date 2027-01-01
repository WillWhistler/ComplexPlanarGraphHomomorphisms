module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LeafLits

/-!
# The representatives of Theorem 43.9, Step 2, at the paper's count and lengths

The representatives of the certificate of a nonzero moment at an odd degree are formed from the given tensors by
juxtaposition and bending, a vector being added whenever it has a new restricted passage. The restricted passages
form a group of at most `n_rep = 3 ^ (φ(T) m⁴)` elements, so there are at most `n_rep` additions, and the strings of
the representatives have at most `2 ^ n_rep · 5` wires, a given tensor having at most five.

The library forms this table (`exists_ordRowTable`, `exists_ordLitTable`) with one key more per line, for the
vanishing expressions, and with the palette words bounded by eight letters. Here:

* **The table from the keys of the nonzero expressions** (`exists_line_table_nz`): when the tuples of the nonzero
  expressions lie in a list of length at most `n`, there are at most `n` representatives, each of depth at most `n`.
  The keys of a vanishing expression are not needed.
* **The keys from full transports** (`lineTuplesNZ_of_fullKeys`), without the spare key for zero.
* **The tuple bound of the ordinary line** (`ordLine_tuplesNZ`): at most `3 ^ (b t²)` keys, `b` the degree of the
  field of the lift and `t` the square of its order.
* **The palette words have at most five letters** (`encCodes_palSorts_le_five`, `wlen_palLeafWord_le_five`): the
  longest primitive state is that of a product of two odd sorts into an even one, or of an odd and an even sort into
  an odd one, `2 + 2 + 1` letters.
* **The row table and the literal table at the sharp count** (`exists_ordRowTable_sharp`,
  `exists_ordLitTable_sharp`): at most `3 ^ (b (q²)²)` leaves, of length at most `2 ^ D · w` for every
  `D ≥ 3 ^ (b (q²)²)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Pair

universe u v w z

/-! ### The table from the keys of the nonzero expressions -/

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Ξ : Type} {T : LineData C} (Xs : Ξ → WordPassages d T)

/-- **The tuple bound on the nonzero expressions**: the tuples (line, `h`, `c⁻¹ t_X(U)`) of the nonzero
expressions lie in a list of length at most `n`. -/
def LineTuplesNZ (n : ℕ) : Prop :=
  ∃ l : List (Σ g' : T.Gl, (T.Lo g' ⟶ T.Lo g') × ∀ x, (Xs x).obj ⊗ T.Lo g' ⟶ T.Lo g' ⊗ (Xs x).obj),
    l.length ≤ n ∧ ∀ (g : T.Gl) (e : LineExpr T g) (c : ℂ) (h : T.Lo g ⟶ T.Lo g), e.ev ≠ 0 →
      e.ev ≫ d.adjoint e.ev = c • h → h ≫ e.ev = e.ev → d.adjoint h = h → c ≠ 0 →
        WordPassages.lineKey Xs e.ev c h ∈ l

/-- **A finite table of columns from the keys of the nonzero expressions**: as `WordPassages.exists_line_table`, with
the tuple bound asked only of the nonzero expressions. There are at most `n` representatives, each nonzero and of
depth at most `n`, and every row over them vanishes or is a representative followed by a natural map. -/
theorem exists_line_table_nz (n : ℕ) (Ys : List T.Y) (gram : LineGram d T) (pos : LinePos d T)
    (proj : WordPassages.LineProj Xs) (fin : LineTuplesNZ Xs n) :
    ∃ reps : List (Σ g, LineExpr T g), reps.length ≤ n ∧ (∀ r ∈ reps, r.2.depth ≤ n ∧ r.2.ev ≠ 0) ∧
      ∀ e ∈ LineExpr.rowsOver reps Ys, e.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = e.1)
        (B : T.ob r.2.wd ⟶ T.ob e.2.wd), (∀ x, (Xs x).Natural B) ∧
          r.2.ev ≫ B = eqToHom (congrArg T.Lo hg) ≫ e.2.ev := by
  classical
  unfold LineGram at gram
  unfold LinePos at pos
  unfold WordPassages.LineProj at proj
  obtain ⟨l, hl, hmem⟩ := fin
  choose cE hE hspec using gram
  have hcne : ∀ g (e : LineExpr T g), e.ev ≠ 0 → cE g e ≠ 0 := fun g e he h0 =>
    he (pos g e _ _ (hspec g e).1 h0)
  have hin : ∀ g (e : LineExpr T g), e.ev ≠ 0 →
      ∃ i : Fin l.length, l.get i = WordPassages.lineKey Xs e.ev (cE g e) (hE g e) := fun g e he =>
    List.mem_iff_get.1 (hmem g e _ _ he (hspec g e).1 (hspec g e).2.1 (hspec g e).2.2 (hcne g e he))
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (Fin l.length), ∀ k i, i ∈ S k ↔ ∃ r : Σ g, LineExpr T g,
      r.2.depth ≤ k ∧ r.2.ev ≠ 0 ∧ l.get i = WordPassages.lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2) :=
    ⟨fun k => Finset.univ.filter fun i => ∃ r : Σ g, LineExpr T g, r.2.depth ≤ k ∧ r.2.ev ≠ 0 ∧
      l.get i = WordPassages.lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2), fun k i => by simp⟩
  have hSmono : ∀ k, S k ⊆ S (k + 1) := fun k i hi => by
    obtain ⟨r, hr, h1, h2⟩ := (hS k i).1 hi
    exact (hS (k + 1) i).2 ⟨r, by omega, h1, h2⟩
  have hk : ∃ k ≤ n, S (k + 1) ⊆ S k := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ k ≤ n + 1, k ≤ (S k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk1
        have hne : S k ≠ S (k + 1) := fun h => hno k (by omega) (fun a ha => h ▸ ha)
        have hlt : (S k).card < (S (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSmono k, hne⟩)
        have := ih (by omega)
        omega
    have h1 := hgrow (n + 1) le_rfl
    have h2 : (S (n + 1)).card ≤ l.length := (Finset.card_le_univ _).trans (by simp)
    omega
  obtain ⟨k, hkn, hsub⟩ := hk
  have hex : ∀ i ∈ S k, ∃ r : Σ g, LineExpr T g, r.2.depth ≤ k ∧ r.2.ev ≠ 0 ∧
      l.get i = WordPassages.lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2) := fun i hi => (hS k i).1 hi
  choose pick hpick using hex
  have hrep : ∀ r ∈ (S k).attach.toList.map (fun i => pick i.1 i.2), r.2.depth ≤ k ∧ r.2.ev ≠ 0 := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨(hpick i.1 i.2).1, (hpick i.1 i.2).2.1⟩
  refine ⟨(S k).attach.toList.map fun i => pick i.1 i.2, ?_, fun r hr => ⟨(hrep r hr).1.trans hkn, (hrep r hr).2⟩,
    ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_attach]
    exact ((Finset.card_le_univ _).trans (by simp)).trans hl
  · rintro ⟨g, e⟩ he
    have hdep := LineExpr.depth_le_of_mem_rowsOver (fun r hr => (hrep r hr).1) he
    by_cases h0 : e.ev = 0
    · exact Or.inl h0
    · right
      obtain ⟨i, hi⟩ := hin g e h0
      have hik : i ∈ S k := hsub ((hS (k + 1) i).2 ⟨⟨g, e⟩, hdep, h0, hi⟩)
      have hrm : pick i hik ∈ (S k).attach.toList.map (fun j => pick j.1 j.2) :=
        List.mem_map.2 ⟨⟨i, hik⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩
      obtain ⟨-, hne, ht⟩ := hpick i hik
      generalize pick i hik = r at hrm hne ht
      obtain ⟨g', r⟩ := r
      have hsig := ht.symm.trans hi
      unfold WordPassages.lineKey at hsig
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hsig
      have hpr := eq_of_heq hh
      simp only [Prod.mk.injEq] at hpr
      obtain ⟨hhE, htup⟩ := hpr
      have hu := (hspec _ r).1
      have hhu := (hspec _ r).2.1
      rw [hhE] at hu hhu
      refine ⟨⟨_, r⟩, hrm, rfl, (cE _ r)⁻¹ • (d.adjoint r.ev ≫ e.ev), fun x => ?_, ?_⟩
      · exact SymPlGH.Evaluation.Odd.Detectors.PassNatural.smul _ (passTuple_coeff_natural hu (hspec _ e).1 hhu
          (hspec _ e).2.1 (hspec _ e).2.2 (hcne _ r hne) (hcne _ e h0) (proj _ r x) (proj _ e x) (congrFun htup x))
      · simp only [eqToHom_refl, Category.id_comp]
        exact line_coeff_comp hu (hspec _ e).2.1 (hcne _ r hne)

end Table

/-! ### The keys from full transports -/

section Keys

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] {d : MonoidalDagger C}
  {Ξ : Type} {T : LineData C} (Xs : Ξ → WordPassages d T)

/-- **A support index and one full transport per passage determine the key of a nonzero expression**: with at most
`k` support indices per line and at most `B` transports per passage, the keys of the nonzero expressions lie in a
list of length at most `a k B^j`, for `a` lines and `j` passages. No key is spent on the vanishing expressions. -/
theorem lineTuplesNZ_of_fullKeys [Fintype Ξ] [Fintype T.Gl] {a k j B : ℕ}
    (ha : Fintype.card T.Gl ≤ a) (hj : Fintype.card Ξ ≤ j) (hB : 1 ≤ B)
    (P : T.Gl → Type w) [∀ g, Fintype (P g)]
    (U : ∀ g, P g → Ξ → Type z) [∀ g p x, Fintype (U g p x)]
    (supportBound : ∀ g, Fintype.card (P g) ≤ k)
    (tupleBound : ∀ g p x, Fintype.card (U g p x) ≤ B)
    (support : ∀ g, P g → (T.Lo g ⟶ T.Lo g))
    (restrict : ∀ g p x, U g p x → ((Xs x).obj ⊗ T.Lo g ⟶ T.Lo g ⊗ (Xs x).obj))
    (lift : ∀ (g : T.Gl) (e : LineExpr T g), e.ev ≠ 0 →
      ∃ (p : P g) (b : ℂ), e.ev ≫ d.adjoint e.ev = b • support g p ∧ support g p ≫ e.ev = e.ev ∧
        ∀ x, ∃ u : U g p x, restrict g p x u = b⁻¹ • (Xs x).lineTuple e.ev) :
    LineTuplesNZ Xs (a * k * B ^ j) := by
  classical
  let Codes := Σ g : T.Gl, Σ p : P g, ∀ x, U g p x
  let read : Codes → (Σ g : T.Gl, (T.Lo g ⟶ T.Lo g) × ∀ x, (Xs x).obj ⊗ T.Lo g ⟶ T.Lo g ⊗ (Xs x).obj) :=
    fun c => ⟨c.1, support c.1 c.2.1, fun x => restrict c.1 c.2.1 x (c.2.2 x)⟩
  have card (g : T.Gl) : Fintype.card (Σ p : P g, ∀ x, U g p x) ≤ k * B ^ j := by
    rw [Fintype.card_sigma]
    have per (p : P g) : Fintype.card (∀ x, U g p x) ≤ B ^ j := by
      rw [Fintype.card_pi]
      calc
        _ ≤ ∏ _x : Ξ, B := Finset.prod_le_prod fun x _ => tupleBound g p x
        _ = B ^ Fintype.card Ξ := by simp
        _ ≤ _ := Nat.pow_le_pow_right hB hj
    calc
      _ ≤ ∑ _p : P g, B ^ j := Finset.sum_le_sum fun p _ => per p
      _ = Fintype.card (P g) * B ^ j := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (supportBound g)
  refine ⟨(Finset.univ : Finset Codes).toList.map read, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_univ]
    unfold Codes
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _g : T.Gl, k * B ^ j := Finset.sum_le_sum fun g _ => card g
      _ = Fintype.card T.Gl * (k * B ^ j) := by simp
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ ha
  · intro g e c h he hgram hfix _ hc
    apply List.mem_map.mpr
    obtain ⟨p, b, hb, hpfix, hu⟩ := lift g e he
    have hscale : c • h = b • support g p := hgram.symm.trans hb
    have hsc := congrArg (fun f => f ≫ e.ev) hscale
    simp only [Linear.smul_comp, hfix, hpfix] at hsc
    have hbc : b = c := (smul_left_injective ℂ he hsc).symm
    subst b
    have hp : support g p = h := smul_right_injective _ hc hscale.symm
    choose t ht using hu
    exact ⟨⟨g, p, t⟩, by simp, by simp only [read, WordPassages.lineKey, hp, ht]⟩

end Keys

/-! ### The ordinary line -/

namespace OrdLine

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Compile SymPlGH.Decision.Run
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Chains SymPlGH.Assembly SymPlGH.FiniteType
open Module Matrix SymPlGH.Decision.Bounded SymPlGH.Decision.RealTest

/-! #### The palette words -/

/-- The letters of the encoding of the sorts of a product `[b₁, b₂] → [b₁ xor b₂]`, or of its adjoint. -/
theorem encCodes_mu_le (a : ℕ) (b₁ b₂ : Bool) :
    (encCodes a ([b₁, b₂].reverse ++ [xor b₁ b₂])).length ≤ 5 ∧
      (encCodes a ([xor b₁ b₂].reverse ++ [b₁, b₂])).length ≤ 5 := by
  cases b₁ <;> cases b₂ <;> simp [encCodes]

/-- **The primitive state of a palette entry has at most five letters** in the carrier: the sorts of a product of
two sorts into one have at most two odd sorts among three (`2 + 2 + 1`), every other entry at most two sorts. -/
theorem encCodes_palSorts_le_five (a k : ℕ) : (encCodes a (palSorts k)).length ≤ 5 := by
  unfold palSorts srcSA tgtSA
  by_cases hk : k % 2 = 1
  · simp only [hk, ite_true]
    unfold srcB tgtB
    by_cases h4 : k / 2 < 4
    · simp only [h4, ite_true]
      exact (encCodes_mu_le a _ _).2
    · simp only [h4, ite_false]
      split_ifs <;> first | omega | (simp [encCodes]; try (split_ifs <;> simp))
  · simp only [hk, ite_false]
    unfold srcB tgtB
    by_cases h4 : k / 2 < 4
    · simp only [h4, ite_true]
      exact (encCodes_mu_le a _ _).1
    · simp only [h4, ite_false]
      split_ifs <;> first | omega | (simp [encCodes]; try (split_ifs <;> simp))

/-- **The palette leaves have at most five letters.** -/
theorem leafLen_le_fiveAt (c : SheetCode) (k : ℕ) : leafLenAt pf c k ≤ 5 := by
  unfold leafLenAt
  split_ifs
  · exact encCodes_palSorts_le_five 0 k
  · omega

/-- `leafLen_le_fiveAt` at the period of the procedure. -/
theorem leafLen_le_five (c : SheetCode) (k : ℕ) : leafLen c k ≤ 5 :=
  leafLen_le_fiveAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (k := k)

theorem wlen_palLeafWord_le_fiveAt (c : SheetCode) {k : ℕ} (hk : k < npAt pf c + 1) :
    SymPlGH.Decision.Spaces.Fibres.wlen (palLeafWordAt pf c k) ≤ 5 :=
  (wlen_palLeafWordAt pf c hk).trans_le (leafLen_le_fiveAt pf c k)

/-- `wlen_palLeafWord_le_fiveAt` at the period of the procedure. -/
theorem wlen_palLeafWord_le_five (c : SheetCode) {k : ℕ} (hk : k < np c + 1) :
    SymPlGH.Decision.Spaces.Fibres.wlen (palLeafWord c k) ≤ 5 :=
  wlen_palLeafWord_le_fiveAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (k := k) (hk := hk)

/-! #### The tuple bound -/

section Bound

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ}
  {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : OrdinaryFRT M)
  [CharZero K] [FiniteDimensional ℚ K] (N : ℕ) (pw : ℕ → Word Unit)
  (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ())))

/-- The passages of the aggregate detector through the words of the leaf line. -/
abbrev aggWords :=
  fun _ : Unit => (liftAggDetector L hdiag scale frt).atWords (leafLineData N pw pv cup)

/-- **The tuple bound of the ordinary line on the nonzero expressions**: at most `3^(b t²)` keys, `b` the degree of
the field of the lift and `t` the square of its order. -/
theorem ordLine_tuplesNZ (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup) :
    LineTuplesNZ (aggWords L hdiag scale frt N pw pv cup) (3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) := by
  obtain ⟨hfin, hcard⟩ := lineTupleSet_finite_ncard L hdiag scale frt N pw pv cup hpv hcup
  let _instS : Fintype ↥(lineTupleSet L hdiag frt N pw pv cup) := hfin.fintype
  let _instG : Fintype (leafLineData N pw pv cup).Gl := inferInstanceAs (Fintype Unit)
  have h := lineTuplesNZ_of_fullKeys (aggWords L hdiag scale frt N pw pv cup)
    (a := 1) (k := 1) (j := 1) (B := 3 ^ (finrank ℚ K * (L.order * L.order) ^ 2))
    Fintype.card_unit.le Fintype.card_unit.le (Nat.one_le_pow _ _ (by norm_num))
    (fun _ => Unit) (fun _ _ _ => ↥(lineTupleSet L hdiag frt N pw pv cup))
    (fun _ => Fintype.card_unit.le)
    (fun _ _ _ => Fintype.card_eq_nat_card.trans_le ((Nat.card_coe_set_eq _).trans_le hcard))
    (fun _ _ => 𝟙 _)
    (fun _ _ _ t => ofSflat ((BimCat.mat t.1).submatrix (tupleOut L.order).symm (tupleIn L.order).symm +
      restSwap (pinchChannel (liftAtoms L frt))))
    (fun g e he => ⟨(), stateGram e.ev, gram_eq_stateGram e.ev, Category.id_comp _, fun _ =>
      ⟨⟨trivTuple (resTuple L hdiag frt e.ev), g, e, he, rfl⟩,
        restrict_trivTuple L hdiag scale frt e.ev (stateGram_ne_zero he)⟩⟩)
  have e : 1 * 1 * (3 ^ (finrank ℚ K * (L.order * L.order) ^ 2)) ^ 1 = 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) := by
    rw [sq L.order]
    ring
  rw [e] at h
  exact h

end Bound

/-! #### The row table and the literal table -/

section Table

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit)
  (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ())))
  (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOfAt pf c))

/-- **The row table of the ordinary line at the sharp count** (Theorem 43.9, Step 2): at most `3^(b (q²)²)` leaf
expressions, plain and of depth at most that bound, hence of length at most `2^(3^(b (q²)²)) w`, such that every row
of the table over them is a coefficient times one leaf, the coefficient being the flat matrix of a map natural for
the aggregate detector. -/
theorem exists_ordRowTable_sharpAt [CharZero K] [FiniteDimensional ℚ K]
    (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpwl : ∀ k < npAt pf c + 1, SymPlGH.Decision.Spaces.Fibres.wlen (pw k) = leafLenAt pf c k)
    {w : ℕ} (hw : 2 ≤ w) (hpww : ∀ k < npAt pf c + 1, SymPlGH.Decision.Spaces.Fibres.wlen (pw k) ≤ w) :
    ∃ (nl : ℕ) (e : ℕ → LeafExpr) (leaf : ORow → ℕ) (coef : ORow → FM),
      nl ≤ 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ∧
      (∀ b < nl, (e b).Plain ∧ (e b).depth ≤ 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ∧
        SymPlGH.Decision.Spaces.Fibres.wlen ((e b).word pw) ≤ 2 ^ (3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) * w) ∧
      ∀ r ∈ oRowsAt pf c nl, leaf r < nl ∧
        rowValAt pf c Lv J (fun a => SymPlGH.Decision.Spaces.Fibres.wlen ((e a).word pw))
            (fun a => ordLeafValAt pf c Lv J pw (e a)) r =
          fmul (qOfAt pf c ^ rowLen (fun a => SymPlGH.Decision.Spaces.Fibres.wlen ((e a).word pw)) r)
            (qOfAt pf c ^ SymPlGH.Decision.Spaces.Fibres.wlen ((e (leaf r)).word pw)) 1 (coef r)
            (ordLeafValAt pf c Lv J pw (e (leaf r))) ∧
        Boxed (qOfAt pf c ^ rowLen (fun a => SymPlGH.Decision.Spaces.Fibres.wlen ((e a).word pw)) r)
          (qOfAt pf c ^ SymPlGH.Decision.Spaces.Fibres.wlen ((e (leaf r)).word pw)) (coef r) ∧
        ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩),
          SymPlGH.Decision.Spaces.Fibres.wlen X = SymPlGH.Decision.Spaces.Fibres.wlen ((e (leaf r)).word pw) ∧
          SymPlGH.Decision.Spaces.Fibres.wlen Y =
            rowLen (fun a => SymPlGH.Decision.Spaces.Fibres.wlen ((e a).word pw)) r ∧
          (liftAggDetector L hdiag scale frt).Natural B ∧ coef r = matE (treeNum ev Y) (treeNum ev X) (sflat B) := by
  classical
  obtain ⟨reps, hlen, hreps, hrows⟩ := exists_line_table_nz (aggWords L hdiag scale frt (npAt pf c + 1) pw pv cup)
    (3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) [()]
    (ordLine_gram (npAt pf c + 1) pw pv cup) (ordLine_pos (npAt pf c + 1) pw pv cup)
    (ordLine_proj L hdiag scale frt (npAt pf c + 1) pw pv cup hpv hcup)
    (ordLine_tuplesNZ L hdiag scale frt (npAt pf c + 1) pw pv cup hpv hcup)
  have hempty : ORow.empty ∈ oRowsAt pf c reps.length := List.mem_cons_self
  have hnl : 0 < reps.length := by
    rcases hrows _ (rowExpr_memAt pf pw pv cup c reps hempty) with h0 | ⟨r, hr, -⟩
    · exfalso
      have h1 := exprLeaf_valAt pf L c Lv J pw pv cup ev hpvl hcupl (unitLeaf (npAt pf c + 1) pw pv cup)
      have h2 : exprMat (npAt pf c + 1) pw pv cup (unitLeaf (npAt pf c + 1) pw pv cup) = 0 :=
        (congrArg sflat h0).trans sflat_zero
      rw [exprLeaf_unitLeaf, h2, matE_zero] at h1
      have h3 := congrFun (congrFun h1 0) 0
      simp [ordLeafValAt, fid] at h3
    · exact List.length_pos_of_mem hr
  have key := fun (r : ORow) (hr : r ∈ oRowsAt pf c reps.length) =>
    row_coefAt pf L hdiag scale frt c Lv J pw pv cup ev hpvl hcupl reps hnl (rowExprAt pf pw pv cup c reps r)
      (hrows _ (rowExpr_memAt pf pw pv cup c reps hr))
  choose! leaf hleaf coef hval hbox hnat using key
  refine ⟨reps.length, fun a => exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a), leaf, coef, hlen,
    fun b hb => ?_, fun r hr => ?_⟩
  · obtain ⟨hd, -⟩ := hreps _ (repAt_memAt pf pw pv cup c reps hb)
    have hdep : (exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)).depth ≤
        3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) := (depth_exprLeaf (npAt pf c + 1) pw pv cup _).trans_le hd
    refine ⟨plain_exprLeaf (npAt pf c + 1) pw pv cup _, hdep, ?_⟩
    have hl := LineExpr.len_wd_le (T := leafLineData (npAt pf c + 1) pw pv cup) SymPlGH.Decision.Spaces.Fibres.wlen hw
      (fun i => by
        show SymPlGH.Decision.Spaces.Fibres.wlen ((lineLeaf (npAt pf c + 1) i).word pw) ≤ w
        unfold lineLeaf
        split_ifs with h
        · exact Nat.zero_le _
        · exact hpww _ (by omega))
      (fun _ _ => rfl) (fun _ a => by
        show 1 + SymPlGH.Decision.Spaces.Fibres.wlen a + 1 = SymPlGH.Decision.Spaces.Fibres.wlen a + 2; omega)
      (repAtAt pf pw pv cup c reps b).2
    rw [← depth_exprLeaf (npAt pf c + 1) pw pv cup] at hl
    calc SymPlGH.Decision.Spaces.Fibres.wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)).word pw)
        = SymPlGH.Decision.Spaces.Fibres.wlen (exprWord (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)) :=
          (wlen_exprWord (npAt pf c + 1) pw pv cup _).symm
      _ ≤ 2 ^ (exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)).depth * w := hl
      _ ≤ 2 ^ (3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) * w :=
        Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num) hdep)
  · refine ⟨hleaf r hr, ?_, ?_, ?_⟩
    · rw [rowVal_rowExprAt pf pw pv cup c reps Lv J hr, rowLen_rowExprAt pf pw pv cup c reps hpwl hr]
      exact hval r hr
    · rw [rowLen_rowExprAt pf pw pv cup c reps hpwl hr]
      exact hbox r hr
    · rw [rowLen_rowExprAt pf pw pv cup c reps hpwl hr]
      exact hnat r hr

/-- `exists_ordRowTable_sharpAt` at the period of the procedure. -/
theorem exists_ordRowTable_sharp {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k)) (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ()))) (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOf c)) [CharZero K] [FiniteDimensional ℚ K]
    (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrim c Lv J k)
    (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palVal c Lv 12)
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpwl : ∀ k < np c + 1, SymPlGH.Decision.Spaces.Fibres.wlen (pw k) = leafLen c k)
    {w : ℕ} (hw : 2 ≤ w) (hpww : ∀ k < np c + 1, SymPlGH.Decision.Spaces.Fibres.wlen (pw k) ≤ w) :
    ∃ (nl : ℕ) (e : ℕ → LeafExpr) (leaf : ORow → ℕ) (coef : ORow → FM),
      nl ≤ 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ∧
      (∀ b < nl, (e b).Plain ∧ (e b).depth ≤ 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ∧
        SymPlGH.Decision.Spaces.Fibres.wlen ((e b).word pw) ≤ 2 ^ (3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) * w) ∧
      ∀ r ∈ oRows c nl, leaf r < nl ∧
        rowVal c Lv J (fun a => SymPlGH.Decision.Spaces.Fibres.wlen ((e a).word pw))
            (fun a => ordLeafVal c Lv J pw (e a)) r =
          fmul (qOf c ^ rowLen (fun a => SymPlGH.Decision.Spaces.Fibres.wlen ((e a).word pw)) r)
            (qOf c ^ SymPlGH.Decision.Spaces.Fibres.wlen ((e (leaf r)).word pw)) 1 (coef r)
            (ordLeafVal c Lv J pw (e (leaf r))) ∧
        Boxed (qOf c ^ rowLen (fun a => SymPlGH.Decision.Spaces.Fibres.wlen ((e a).word pw)) r)
          (qOf c ^ SymPlGH.Decision.Spaces.Fibres.wlen ((e (leaf r)).word pw)) (coef r) ∧
        ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩),
          SymPlGH.Decision.Spaces.Fibres.wlen X = SymPlGH.Decision.Spaces.Fibres.wlen ((e (leaf r)).word pw) ∧
          SymPlGH.Decision.Spaces.Fibres.wlen Y =
            rowLen (fun a => SymPlGH.Decision.Spaces.Fibres.wlen ((e a).word pw)) r ∧
          (liftAggDetector L hdiag scale frt).Natural B ∧ coef r = matE (treeNum ev Y) (treeNum ev X) (sflat B) :=
  exists_ordRowTable_sharpAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (q := q) (K := K) (ι := ι) (M := M) (L := L) (hdiag := hdiag) (scale := scale) (frt := frt) (c := c) (Lv := Lv) (J := J) (pw := pw) (pv := pv) (cup := cup) (ev := ev) (hpvl := hpvl) (hcupl := hcupl) (hpv := hpv) (hcup := hcup) (hpwl := hpwl) (w := w) (hw := hw) (hpww := hpww)

/-- **The literal table of the ordinary line at the sharp count** (Theorem 43.9, Step 2): as
`exists_ordLitTable`, with at most `3^(b (q²)²)` leaves, of length at most `2^D w` for every `D ≥ 3^(b (q²)²)`. -/
theorem exists_ordLitTable_sharpAt [CharZero K] [FiniteDimensional ℚ K]
    (hJb : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J)
    (hJi : fmul (qOfAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) J = fid (qOfAt pf c))
    {s : ℂ} (hs : s ≠ 0) {Jl : List (List NumC)} (hJl : J = s • litVal Lv (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jl)
    (hJg : LitGood Lv (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jl)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpwl : ∀ k < npAt pf c + 1, SymPlGH.Decision.Spaces.Fibres.wlen (pw k) = leafLenAt pf c k)
    {w : ℕ} (hw : 2 ≤ w) (hpww : ∀ k < npAt pf c + 1, SymPlGH.Decision.Spaces.Fibres.wlen (pw k) ≤ w)
    {D : ℕ} (hD : 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ≤ D) :
    ∃ T : OrdLitTableAt pf c Lv, T.J = J ∧ T.nl ≤ 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ∧
      (∀ b < T.nl, T.len b ≤ 2 ^ D * w) ∧
      (∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤
        leafLitLTAt pf c (tyNorm (.list (.list Prog.numT)) Jl) D w) ∧
      (∀ b < T.nl, ∃ (e : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = SymPlGH.Decision.Spaces.Fibres.wlen (e.word pw) ∧
        leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J pw e) ∧
      ∀ r ∈ oRowsAt pf c T.nl, ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) (μ : ℂ),
        SymPlGH.Decision.Spaces.Fibres.wlen X = T.len (T.leaf r) ∧ SymPlGH.Decision.Spaces.Fibres.wlen Y = rowLen T.len r ∧ (liftAggDetector L hdiag scale frt).Natural B ∧
          T.coef r = μ • matE (treeNum ev Y) (treeNum ev X) (sflat B) := by
  obtain ⟨nl, e, leaf, coef, hnl, he, hrows⟩ := exists_ordRowTable_sharpAt pf L hdiag scale frt c Lv J pw pv cup ev hpvl hcupl
    hpv hcup hpwl hw hpww
  set J₀ := litVal Lv (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jl
  set σ : ℕ → ℂ := fun a => s ^ leafXAt pf c (e a) * star s ^ leafXcAt pf c (e a)
  have hσ0 : ∀ a, σ a ≠ 0 := fun a => mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ (star_ne_zero.2 hs))
  have hlit : ∀ b < nl, LitGood Lv (qOfAt pf c ^ SymPlGH.Decision.Spaces.Fibres.wlen ((e b).word pw)) 1 (leafLitAt pf c Jl pw (e b)) ∧
      leafValAt pf c Lv (SymPlGH.Decision.Spaces.Fibres.wlen ((e b).word pw)) (leafLitAt pf c Jl pw (e b)) = (σ b)⁻¹ • ordLeafValAt pf c Lv J pw (e b) := by
    intro b hb
    obtain ⟨hg, hv⟩ := leafLit_specAt pf hJg hpal hpwl (e b) (he b hb).1
    refine ⟨hg, ?_⟩
    rw [leafValAt, hv, hJl, ordLeafVal_smulJAt pf c pw Lv s J₀ (e b) (he b hb).1, smul_smul, inv_mul_cancel₀ (hσ0 b),
      one_smul]
  let T : OrdLitTableAt pf c Lv :=
    { J := J
      nl := nl
      len := fun a => SymPlGH.Decision.Spaces.Fibres.wlen ((e a).word pw)
      lit := fun a => leafLitAt pf c Jl pw (e a)
      leaf := leaf
      coef := fun r => (σ (leaf r) * (rowLeafScale σ r)⁻¹) • coef r
      J_boxed := hJb
      J_iso := hJi
      lit_good := fun a ha i hi j hj => (hlit a ha).1 i hi j hj
      leaf_lt := fun r hr => (hrows r hr).1
      coef_boxed := fun r hr => (hrows r hr).2.2.1.smul _
      row_eq := fun r hr => by
        obtain ⟨hlt, hval, -, -⟩ := hrows r hr
        rw [rowVal_congrAt pf c Lv J (fun a ha => (hlit a ha).2) hr, rowVal_inv_smulAt, hval, (hlit _ hlt).2, fmul_smul_left,
          fmul_smul_right, smul_smul]
        congr 1
        rw [mul_comm (σ (leaf r)), mul_assoc, mul_inv_cancel₀ (hσ0 _), mul_one] }
  refine ⟨T, rfl, hnl, fun b hb => ?_, fun b hb => ?_, fun b hb => ⟨e b, (σ b)⁻¹, inv_ne_zero (hσ0 b), rfl,
    (hlit b hb).2⟩, fun r hr => ?_⟩
  · exact (he b hb).2.2.trans (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num) hD))
  · have hn := leafLit_litNormAt pf (c := c) (Jl := Jl) (pw := pw) (litNorm_of_tyNorm Jl) (by omega)
      (fun k hk => litNorm_palStateAt pf c hk) hpwl hpww (e b) (he b hb).1
    refine (tyNorm_leafLitAt pf hpwl (e b) (he b hb).1 hn).trans ?_
    refine Nat.mul_le_mul ?_ (Nat.add_le_add_right (leafEntryB_mono _ _ _ _ ((he b hb).2.1.trans hD)) 2)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      ((he b hb).2.2.trans (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num) hD))))
  · obtain ⟨-, -, -, X, Y, B, hX, hY, hB, hC⟩ := hrows r hr
    exact ⟨X, Y, B, σ (leaf r) * (rowLeafScale σ r)⁻¹, hX, hY, hB, by rw [← hC]⟩

/-- `exists_ordLitTable_sharpAt` at the period of the procedure. -/
theorem exists_ordLitTable_sharp {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k)) (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ()))) (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOf c)) [CharZero K] [FiniteDimensional ℚ K]
    (hJb : Boxed (qOf c * qOf c) (qOf c) J)
    (hJi : fmul (qOf c) (qOf c * qOf c) (qOf c) (fadj (qOf c * qOf c) (qOf c) J) J = fid (qOf c))
    {s : ℂ} (hs : s ≠ 0) {Jl : List (List NumC)} (hJl : J = s • litVal Lv (qOf c * qOf c) (qOf c) Jl)
    (hJg : LitGood Lv (qOf c * qOf c) (qOf c) Jl)
    (hpal : ∀ x ∈ ordPal c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrim c Lv J k)
    (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palVal c Lv 12)
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpwl : ∀ k < np c + 1, SymPlGH.Decision.Spaces.Fibres.wlen (pw k) = leafLen c k)
    {w : ℕ} (hw : 2 ≤ w) (hpww : ∀ k < np c + 1, SymPlGH.Decision.Spaces.Fibres.wlen (pw k) ≤ w)
    {D : ℕ} (hD : 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ≤ D) :
    ∃ T : OrdLitTable c Lv, T.J = J ∧ T.nl ≤ 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ∧
      (∀ b < T.nl, T.len b ≤ 2 ^ D * w) ∧
      (∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤
        leafLitLT c (tyNorm (.list (.list Prog.numT)) Jl) D w) ∧
      (∀ b < T.nl, ∃ (e : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = SymPlGH.Decision.Spaces.Fibres.wlen (e.word pw) ∧
        leafVal c Lv (T.len b) (T.lit b) = μ • ordLeafVal c Lv J pw e) ∧
      ∀ r ∈ oRows c T.nl, ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) (μ : ℂ),
        SymPlGH.Decision.Spaces.Fibres.wlen X = T.len (T.leaf r) ∧ SymPlGH.Decision.Spaces.Fibres.wlen Y = rowLen T.len r ∧ (liftAggDetector L hdiag scale frt).Natural B ∧
          T.coef r = μ • matE (treeNum ev Y) (treeNum ev X) (sflat B) :=
  exists_ordLitTable_sharpAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (q := q) (K := K) (ι := ι) (M := M) (L := L) (hdiag := hdiag) (scale := scale) (frt := frt) (c := c) (Lv := Lv) (J := J) (pw := pw) (pv := pv) (cup := cup) (ev := ev) (hJb := hJb) (hJi := hJi) (s := s) (hs := hs) (Jl := Jl) (hJl := hJl) (hJg := hJg) (hpal := hpal) (hpvl := hpvl) (hcupl := hcupl) (hpv := hpv) (hcup := hcup) (hpwl := hpwl) (w := w) (hw := hw) (hpww := hpww) (D := D) (hD := hD)

end Table

end OrdLine

end SymPlGH.Paper.OddMomentSharp
