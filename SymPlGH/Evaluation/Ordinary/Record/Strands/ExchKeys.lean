module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedPlain
public import SymPlGH.Evaluation.Ordinary.Record.Strands.SplitKeys

/-!
# The line exchange from letters read off by keys

Lemma 17.19 (the exchange of Lemma 17.8, which keeps the grade of the `X` only when the line is
homogeneous). A line exchange reads the grade of its `X` on both sides from its tags: its program crosses the two
strands of the line past the four strands of `X` and puts one letter on every strand, those of `X` from the transition
of its first tag to that of its second, those of the line at the unit transition (`exchT`). Its kernel is
the sign of the eight crossings times the product of its six letters (`kern_exch_apply`); at the strand coordinates of
tuples of coordinates it is the sign times the value of its letters at their positions (`exch_atomMatAt_tup`), the
condition and the positions determining the strand lists (`exchPos_det`), and a nonzero entry of its program is a
nonzero such value (`exchT_posVal_ne`). With its letters read off by keys from its block at the configuration and
the label, the form of a line exchange and its output and input conditions follow (`exch_lform_of_keys`,
`exch_out_of_keys`, `exch_kill_of_keys`), and its block vanishes off the law when its nonzero entries step the labels
of the paths by the line and the tags (`exch_hlaw_of_steps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Lists of six strands -/

/-- A list of length six lists its six entries. -/
theorem list_eq_of_length_six {α : Type} {l : List α} (h : l.length = 6) :
    ∃ a₀ a₁ a₂ a₃ a₄ a₅, l = [a₀, a₁, a₂, a₃, a₄, a₅] := by
  rcases l with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, _ | ⟨a₅, _ | ⟨a₆, l⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a₀, a₁, a₂, a₃, a₄, a₅, rfl⟩

/-! ## Letters keeping the transitions -/

section Letters

variable {G : Type} [DecidableEq G] {n sd : ℕ} (crd : G × Fin n ↪ Fin sd) {K : Type} [Field K]

/-- A letter keeping the transitions at two coordinates of one transition is its matrix at the transition. -/
theorem gradedL_blockL_id_crd (W : G → Matrix (Fin n) (Fin n) K) (g : G) (μ ν : Fin n) :
    gradedL crd (blockL id W) (crd (g, μ)) (crd (g, ν)) = W g μ ν := by
  rw [gradedL_crd]
  simp [blockL]

/-- A nonzero entry of a letter keeping the transitions from a coordinate at `g` sits at a coordinate at `g`. -/
theorem exists_of_gradedL_blockL_ne {W : G → Matrix (Fin n) (Fin n) K} {y : Fin sd} {g : G} {ν : Fin n}
    (h : gradedL crd (blockL id W) y (crd (g, ν)) ≠ 0) : ∃ μ, y = crd (g, μ) := by
  obtain ⟨g', i', g'', i, hy, hx, hF⟩ := gradedL_ne_zero crd h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (crd.injective hx)
  have e := blockL_ne_zero hF
  exact ⟨i', by rw [hy, e]; rfl⟩

/-- A nonzero diagonal entry of a reader letter sits at a real coordinate with a nonzero diagonal entry of its matrix at
the transition of the coordinate. -/
theorem exists_of_readerL_diag_ne {F : G → Matrix (Fin n) (Fin n) K} {z : Fin sd} (h : readerL crd F z z ≠ 0) :
    ∃ g μ, z = crd (g, μ) ∧ F g μ μ ≠ 0 := by
  unfold readerL at h
  obtain ⟨g', i', g, i, hy, hx, hF⟩ := gradedL_ne_zero crd h
  rw [hy] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (crd.injective hx)
  refine ⟨g', i', hy, ?_⟩
  simpa [blockL] using hF

end Letters


/-! ## Conditions and positions -/

section Positions

variable {G : Type} {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)

/-- **The condition of a line exchange at strand coordinates**: the two strands of the line at `t` at both ends, the
four strands of `X` at `g.1` on the input and at `g.2.1` on the output. -/
def ExchCond (g : G × G × G) (t : G) (ys xs : List (Fin sd)) : Prop :=
  ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.1, crdAt crd ys 2),
      crd (g.2.1, crdAt crd ys 3), crd (t, crdAt crd ys 4), crd (t, crdAt crd ys 5)] ∧
    xs = [crd (t, crdAt crd xs 0), crd (t, crdAt crd xs 1), crd (g.1, crdAt crd xs 2), crd (g.1, crdAt crd xs 3),
      crd (g.1, crdAt crd xs 4), crd (g.1, crdAt crd xs 5)]

/-- **The positions of the letters of a line exchange**: the letter `j < 4` from the strand `j` of the input `X` to the
strand `j` of the output `X`, the letters `4` and `5` from the strands of the input line to those of the output
line. -/
def exchPos : Fin 6 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun ys xs => (crdAt crd ys 0, crdAt crd xs 2), fun ys xs => (crdAt crd ys 1, crdAt crd xs 3),
    fun ys xs => (crdAt crd ys 2, crdAt crd xs 4), fun ys xs => (crdAt crd ys 3, crdAt crd xs 5),
    fun ys xs => (crdAt crd ys 4, crdAt crd xs 0), fun ys xs => (crdAt crd ys 5, crdAt crd xs 1)]

/-- The condition and the positions of a line exchange determine the strand lists. -/
theorem exchPos_det (g : G × G × G) (t : G) (ys xs ys' xs' : List (Fin sd)) (h : ExchCond crd g t ys xs)
    (h' : ExchCond crd g t ys' xs') (hp : ∀ j, exchPos crd j ys xs = exchPos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 : (crdAt crd ys 0, crdAt crd xs 2) = (crdAt crd ys' 0, crdAt crd xs' 2) := hp 0
  have h1 : (crdAt crd ys 1, crdAt crd xs 3) = (crdAt crd ys' 1, crdAt crd xs' 3) := hp 1
  have h2 : (crdAt crd ys 2, crdAt crd xs 4) = (crdAt crd ys' 2, crdAt crd xs' 4) := hp 2
  have h3 : (crdAt crd ys 3, crdAt crd xs 5) = (crdAt crd ys' 3, crdAt crd xs' 5) := hp 3
  have h4 : (crdAt crd ys 4, crdAt crd xs 0) = (crdAt crd ys' 4, crdAt crd xs' 0) := hp 4
  have h5 : (crdAt crd ys 5, crdAt crd xs 1) = (crdAt crd ys' 5, crdAt crd xs' 1) := hp 5
  simp only [Prod.mk.injEq] at h0 h1 h2 h3 h4 h5
  constructor
  · rw [hy, hy', h0.1, h1.1, h2.1, h3.1, h4.1, h5.1]
  · rw [hx, hx', h4.2, h5.2, h0.2, h1.2, h2.2, h3.2]

end Positions

/-! ## Signs -/

section Signs

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)

/-- **The sign of the crossings of a line exchange** at its input strand list: the line crosses the four strands of
`X`. -/
def exchSg (xs : List (Fin sd)) : K :=
  bitSign (par (xs.getD 1 0) * par (xs.getD 2 0)) * bitSign (par (xs.getD 0 0) * par (xs.getD 2 0)) *
    bitSign (par (xs.getD 1 0) * par (xs.getD 3 0)) * bitSign (par (xs.getD 0 0) * par (xs.getD 3 0)) *
    bitSign (par (xs.getD 1 0) * par (xs.getD 4 0)) * bitSign (par (xs.getD 0 0) * par (xs.getD 4 0)) *
    bitSign (par (xs.getD 1 0) * par (xs.getD 5 0)) * bitSign (par (xs.getD 0 0) * par (xs.getD 5 0))

/-- The sign of the crossings of a line exchange squares to one. -/
theorem exchSg_mul_self (xs : List (Fin sd)) : exchSg (K := K) par xs * exchSg par xs = 1 := by
  have hmul : ∀ a b : K, a * a = 1 → b * b = 1 → a * b * (a * b) = 1 := fun a b ha hb => by
    rw [show a * b * (a * b) = a * a * (b * b) by ring, ha, hb, one_mul]
  unfold exchSg
  refine hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    exact bitSign_mul_self_eq_one _

end Signs

/-! ## The kernel of a line exchange -/

section Kernel

variable {K : Type} [Field K] {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)

/-- **The kernel of a line exchange**: the line strands cross the four strands of `X`, with the signs of the eight
crossings, then one letter on every strand. -/
theorem kern_exch_apply (P₀ P₁ P₂ P₃ M₀ M₁ : Matrix (Fin sd) (Fin sd) K)
    (y₀ y₁ y₂ y₃ y₄ y₅ x₀ x₁ x₂ x₃ x₄ x₅ : Fin sd) :
    kern par [.cross 1, .cross 0, .cross 2, .cross 1, .cross 3, .cross 2, .cross 4, .cross 3, .mat 0 P₀, .mat 1 P₁,
        .mat 2 P₂, .mat 3 P₃, .mat 4 M₀, .mat 5 M₁] [y₀, y₁, y₂, y₃, y₄, y₅] [x₀, x₁, x₂, x₃, x₄, x₅] =
      exchSg par [x₀, x₁, x₂, x₃, x₄, x₅] *
        (P₀ y₀ x₂ * P₁ y₁ x₃ * P₂ y₂ x₄ * P₃ y₃ x₅ * M₀ y₄ x₀ * M₁ y₅ x₁) := by
  simp only [kern, run_cross_cons, Pi.smul_apply, smul_eq_mul]
  simp only [at', swapAt, List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ,
    List.set_cons_zero, List.set_cons_succ, Nat.reduceAdd, Nat.succ_lt_succ_iff, ↓reduceIte, Nat.one_lt_ofNat]
  simp only [run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [at', ite_and, mul_ite, Finset.sum_ite_eq', exchSg]
  ring

/-- A product of six entries on conditions is the product on the conjunction. -/
theorem ite_mul_six {A B C E F H : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable E] [Decidable F]
    [Decidable H] (a b c e f h : K) :
    ((if A then a else 0) * (if B then b else 0) * (if C then c else 0) * (if E then e else 0) *
        (if F then f else 0) * if H then h else 0) =
      if A ∧ B ∧ C ∧ E ∧ F ∧ H then a * b * c * e * f * h else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hE : E <;> by_cases hF : F <;>
    by_cases hH : H <;> simp [hA, hB, hC, hE, hF, hH]

variable {G : Type} [DecidableEq G] {n : ℕ} [NeZero n] (crd : G × Fin n ↪ Fin sd)

/-- **A nonzero entry of the program of a line exchange** is a nonzero value of its letters at their positions, when
one of its words has six strands. -/
theorem exchT_posVal_ne (t g g' h : G) (M : Fin 6 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hk : kern par ((exchT crd t g g' M).map TMove.toMove) ys xs ≠ 0) (hlen : ys.length = 6 ∨ xs.length = 6) :
    posVal (ExchCond crd (g, g', h) t) (exchPos crd) M ys xs ≠ 0 := by
  have hw : ∀ μ ∈ (exchT crd t g g' M).map TMove.toMove, KeepsWidth μ := by
    simp [exchT, exchCrosses, TMove.toMove, KeepsWidth]
  have hl := length_eq_of_kern_ne par hw hk
  obtain ⟨y₀, y₁, y₂, y₃, y₄, y₅, rfl⟩ := list_eq_of_length_six (show ys.length = 6 by omega)
  obtain ⟨x₀, x₁, x₂, x₃, x₄, x₅, rfl⟩ := list_eq_of_length_six (show xs.length = 6 by omega)
  simp only [exchT, exchCrosses, List.cons_append, List.nil_append, List.map_cons, List.map_nil, TMove.toMove] at hk
  rw [kern_exch_apply] at hk
  have hv := right_ne_zero_of_mul hk
  simp only [ne_eq, mul_eq_zero, not_or] at hv
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hv
  obtain ⟨-, j₀, i₂, rfl, rfl, m0⟩ := exists_of_cfgL_ne crd h0
  obtain ⟨-, j₁, i₃, rfl, rfl, m1⟩ := exists_of_cfgL_ne crd h1
  obtain ⟨-, j₂, i₄, rfl, rfl, m2⟩ := exists_of_cfgL_ne crd h2
  obtain ⟨-, j₃, i₅, rfl, rfl, m3⟩ := exists_of_cfgL_ne crd h3
  obtain ⟨-, j₄, i₀, rfl, rfl, m4⟩ := exists_of_cfgL_ne crd h4
  obtain ⟨-, j₅, i₁, rfl, rfl, m5⟩ := exists_of_cfgL_ne crd h5
  refine posVal_ne_zero_iff.2 ⟨by simp [ExchCond, crdAt, crdIdx_crd], fun j => ?_⟩
  fin_cases j
  · simpa [exchPos, crdAt, crdIdx_crd] using m0
  · simpa [exchPos, crdAt, crdIdx_crd] using m1
  · simpa [exchPos, crdAt, crdIdx_crd] using m2
  · simpa [exchPos, crdAt, crdIdx_crd] using m3
  · simpa [exchPos, crdAt, crdIdx_crd] using m4
  · simpa [exchPos, crdAt, crdIdx_crd] using m5

end Kernel

/-! ## The frames of a line exchange -/

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The strand matrix of a line exchange** at the strand coordinates of two tuples of coordinates of the total fibres
is the sign of its crossings times the value of its letters at their positions, at the configuration and the label. -/
theorem exch_atomMatAt_tup [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ : LineLetter N) (b : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o' : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o') (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      exchSg par (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) *
        posVal (ExchCond crd (cfgTrX tagTr lineR trXL (.exch ℓ b) t refs l) 1) (exchPos crd)
          (fun j => frCfg frL t refs (.exch ℓ b j) l)
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  obtain ⟨h, h', j₀, j₁, j₂, j₃, j₄, j₅, hy⟩ := toListS_tupCoords_four_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (exch_output ρ ℓ b) (sOf_odd ρ b) (sOf_ofLine ρ ℓ) o'
  obtain ⟨k, k', i₀, i₁, i₂, i₃, i₄, i₅, hx⟩ := toListS_tupCoords_two_four Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (exch_input ρ ℓ b) (sOf_ofLine ρ ℓ) (sOf_odd ρ b) i
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.exch ℓ b) t refs l, hy, hx]
  unfold roleProgAt
  rw [progMoves_exch]
  simp only [exchT, exchCrosses, List.cons_append, List.nil_append, List.map_cons, List.map_nil, TMove.toMove]
  rw [kern_exch_apply, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, ite_mul_six]
  unfold posVal ExchCond
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
  refine congrArg _ (if_congr ?_ ?_ rfl)
  · simp only [List.cons.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true, true_and]
    tauto
  · simp [Fin.prod_univ_six, exchPos, crdAt, crdIdx_crd]

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] in
/-- **A nonzero entry of the program of a line exchange at a label** is a nonzero value of its letters at the
configuration and the label, when one of its words has six strands. -/
theorem exch_posVal_of_kern [NeZero n] (ℓ : LineLetter N) (b : Bool) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs)
    (l : J₀) (ys xs : List (Fin sd))
    (hk : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
      (.exch ℓ b) t refs) ys xs) ≠ 0) (hlen : ys.length = 6 ∨ xs.length = 6) :
    posVal (ExchCond crd (cfgTrX tagTr lineR trXL (.exch ℓ b) t refs l) 1) (exchPos crd)
      (fun j => frCfg frL t refs (.exch ℓ b j) l) ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  unfold roleProgAt at hk'
  rw [progMoves_exch] at hk'
  exact exchT_posVal_ne par crd _ _ _ _ (fun j => frCfg frL t refs (.exch ℓ b j) l) ys xs hk' hlen

/-- **The form of a line exchange from letters read off by keys** (Lemma 17.27): its letters are read off from its
block at the configuration and the label multiplied entrywise by the sign of its crossings (`hread`). -/
theorem exch_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ : LineLetter N) (b : Bool) {kt : ℕ}
    (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (ExchCond crd (xTrs tagTr lineR trXL l (.exch ℓ b) (v, v₁, v₂)) 1)
      (exchPos crd) (fun j => frL (.exch ℓ b j) v v₁ v₂ l)
      (fun o i => κ (exchSg par
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_signed_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v v₁ v₂ l => ExchCond crd (xTrs tagTr lineR trXL l (.exch ℓ b) (v, v₁, v₂)) 1) (exchPos crd)
    (fun v v₁ v₂ l j => frL (.exch ℓ b j) v v₁ v₂ l)
    (fun _ xs => exchSg par xs) (fun _ xs => exchSg_mul_self par xs)
    (fun t l o i => exch_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj ℓ b t refs l Fr
      tup o i)
    Bc hread hBc hfit hlaw

omit [Fintype G] in
/-- **The output condition of a line exchange from letters read off by keys.** -/
theorem exch_out_of_keys [NeZero n] (ℓ : LineLetter N) (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (ExchCond crd (xTrs tagTr lineR trXL l (.exch ℓ b) (v, v₁, v₂)) 1)
      (exchPos crd) (fun j => frL (.exch ℓ b j) v v₁ v₂ l)
      (fun o i => κ (exchSg par
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.exch ℓ b) (kt := kt) refs Fr
      (ρ.letter (.odd b)) (ρ.letter (CompiledLetter.ofLine ℓ)) (cfgTrXAt tagTr lineR trXL (.exch ℓ b) 1 refs)
        (fun _ _ => 1) :=
  lout_two_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.exch ℓ b) refs Fr tup hsp
    (ρ.letter (.odd b)) (ρ.letter (CompiledLetter.ofLine ℓ)) (cfgTrXAt tagTr lineR trXL (.exch ℓ b) 1 refs)
      (fun _ _ => 1)
    (exch_output ρ ℓ b) (by rw [sOf_odd]; norm_num) (by rw [sOf_ofLine]; norm_num)
    (fun v v₁ v₂ l => ExchCond crd (xTrs tagTr lineR trXL l (.exch ℓ b) (v, v₁, v₂)) 1) (exchPos crd)
    (fun v v₁ v₂ l j => frL (.exch ℓ b j) v v₁ v₂ l)
    (fun v v₁ v₂ l o i => κ (exchSg par
      (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ _ xs hk => exch_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par ℓ b t refs l _ xs
      hk (Or.inl (by rw [List.length_append, digits_trCoord, digits_trCoord, List.length_ofFn, List.length_ofFn,
        sOf_odd, sOf_ofLine])))
    (fun t p q hl o i h => hfit t p q hl o i (right_ne_zero_of_mul h))

omit [Fintype G] in
/-- **The input condition of a line exchange from letters read off by keys.** -/
theorem exch_kill_of_keys [NeZero n] (ℓ : LineLetter N) (b : Bool) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (ExchCond crd (xTrs tagTr lineR trXL l (.exch ℓ b) (v, v₁, v₂)) 1)
      (exchPos crd) (fun j => frL (.exch ℓ b j) v v₁ v₂ l)
      (fun o i => κ (exchSg par
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.exch ℓ b) (kt := kt) refs Fr
      (ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter (.odd b)) (fun _ _ => 1)
        (cfgTrXAt tagTr lineR trXL (.exch ℓ b) 0 refs) :=
  lkill_two_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.exch ℓ b) refs Fr tup hsp
    (ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter (.odd b)) (fun _ _ => 1)
      (cfgTrXAt tagTr lineR trXL (.exch ℓ b) 0 refs)
    (exch_input ρ ℓ b) (by rw [sOf_ofLine]; norm_num) (by rw [sOf_odd]; norm_num)
    (fun v v₁ v₂ l => ExchCond crd (xTrs tagTr lineR trXL l (.exch ℓ b) (v, v₁, v₂)) 1) (exchPos crd)
    (fun v v₁ v₂ l j => frL (.exch ℓ b j) v v₁ v₂ l)
    (fun v v₁ v₂ l o i => κ (exchSg par
      (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ _ ys hk => exch_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par ℓ b t refs l ys _
      hk (Or.inr (by rw [List.length_append, digits_trCoord, digits_trCoord, List.length_ofFn, List.length_ofFn,
        sOf_ofLine, sOf_odd])))
    (fun t p q hl o i h => hfit t p q hl o i (right_ne_zero_of_mul h))

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
