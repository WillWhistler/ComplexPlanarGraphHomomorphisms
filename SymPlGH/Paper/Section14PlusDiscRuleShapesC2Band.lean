module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2

/-!
# Regrouping the expansion of a band at the lifts (Lemma 14.51, a whole string wrapping a disc)

When a whole string wraps a disc, Rule 2 is applied once for each letter, from the inside outwards. At the lifts the
expansion of the wrap is regrouped letter by letter: a tensor product depends on its arms only through their values at
the lifts and the top label of the second arm (`unitL_tensor_congr`), and a tree of natural coupons of value `1`, such as
a tensor product of identities, has the value `1` at the lifts (`unitL_eq_one_of_natural`).

* `unitL_tensor_congr`: **a tensor product at the lifts depends on its arms only through their values and the top label
  of the second arm**;
* `unitL_eq_one_of_natural`: **a tree of natural coupons of value `1` has the value `1` at the lifts**, at consistent
  labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **A tensor product at the lifts depends on its arms only through their values and the top label of the second
arm**, at consistent labels. -/
theorem unitL_tensor_congr (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v u' v' : List (Fin n)}
    (f f' : Expr S u v) (g g' : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (ℓ' : Expr.Labels R.Perms readers (Expr.tensor f' g'))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f' g') ℓ')
    (hf : T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓ.2.1 =
      T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f' ℓ'.2.1)
    (hg : T.unitL laws mat A readers hreaders ρ g ℓ.2.2 = T.unitL laws mat A readers hreaders ρ g' ℓ'.2.2)
    (htop : Expr.top g ℓ.2.2 = Expr.top g' ℓ'.2.2) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) ℓ =
      T.unitL laws mat A readers hreaders ρ (Expr.tensor f' g') ℓ' := by
  refine T.matrix_eq_of_relL laws (leftLift T.σ (u ++ u') ρ) _ _ fun p i j => ?_
  rw [T.unitL_tensor_relL laws hA hT ρ f g ℓ hc, T.unitL_tensor_relL laws hA hT ρ f' g' ℓ' hc', hf, hg, htop]

/-- **A tree of natural coupons of value `1` has the value `1` at the lifts**, at consistent labels: an untwisted
expression without readers whose coupons are natural at every right lift, such as a tensor product of identities. -/
theorem unitL_eq_one_of_natural (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {u : List (Fin n)}
    (e : Expr S u u)
    (hF : SymPlGH.Record.Direct.ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) e)
    (hU : Expr.Untwisted T.σ e) (hv : Expr.value T.dim mat e = 1) (ρ : H) (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ) :
    T.unitL laws mat A readers hreaders ρ e ℓ = 1 := by
  rw [T.unitL_natural hA hT e hF hU ρ ℓ, ite_eq_left (T.isOnes_of_forcedBy readers hA ρ e hF ℓ hc), hv,
    Matrix.one_kronecker_one]


/-- **The empty identity beside a map drops at the lifts**: `1_[] ⊗ g` has the value of `g`, at consistent labels. -/
theorem unitL_tensor_nil_left (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {c e : List (Fin n)}
    (g : Expr S c e) (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) []) g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor (Expr.id []) g) ℓ) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id []) g) ℓ =
      T.unitL laws mat A readers hreaders ρ g ℓ.2.2 := by
  refine T.matrix_eq_of_relL laws (u := []) (u' := c) (leftLift T.σ ([] ++ c) ρ) _ _ fun p i j => ?_
  have hx : ∀ (φ : Matrix R.Reg R.Reg L.K) (a : R.Reg),
      ((φ ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) *ᵥ
        (Pi.single (p, i) 1 : R.Reg × WordIdx T.dim [] → L.K)) (a, ()) =
        (φ *ᵥ fun b => (Pi.single (p, i) 1 : R.Reg × WordIdx T.dim [] → L.K) (b, ())) a := by
    intro φ a
    rw [kron_one_right_mulVec]
    rfl
  rw [T.unitL_tensor_relL laws hA hT ρ _ g ℓ hc, T.unitL_id hA _ [] ℓ.2.1 hc.1, Matrix.one_mulVec,
    T.relL_nil_left laws, T.relL_nil_left laws]
  simp only [hx]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (T.unitL_twistedBy hA ρ g ℓ.2.2) (fun b => (Pi.single (p, i) 1 : R.Reg × WordIdx T.dim [] → L.K) (b, ()))]
  rfl

/-- **A sandwich of a composite is the composite of the sandwiches** (the interchange law at the lifts), at consistent
labels, the sandwiches of the two maps at the labels `sandLab`. -/
theorem unitL_sandwich_of_comp (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (l r : List (Fin n))
    {c m e : List (Fin n)} (X₃ : Expr S c m) (X₂ : Expr S m e)
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor (Expr.comp X₃ X₂) (Expr.id r))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor (Expr.comp X₃ X₂) (Expr.id r))) ℓ) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor (Expr.comp X₃ X₂) (Expr.id r))) ℓ =
      T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor X₂ (Expr.id r)))
          (LiftedLetters.sandLab l r X₂ ℓ.2.2.2.1.2.2) *
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor X₃ (Expr.id r)))
          (LiftedLetters.sandLab l r X₃ ℓ.2.2.2.1.2.1) := by
  have hX := hc.2.1.1
  refine T.unitL_sandwich_comp laws hA hT ρ l r (Expr.comp X₃ X₂) X₂ X₃ ℓ _ _ hc
    (T.sandLab_consistent laws hA ρ l r X₂ _ hX.2.1) (T.sandLab_consistent laws hA ρ l r X₃ _ hX.1)
    (T.unitL_comp hA _ X₃ X₂ _ hX) ?_
  change storedList R A ℓ.2.2.2.1.1 _ = storedList R A (Expr.top X₂ ℓ.2.2.2.1.2.2) _ *
    storedList R A (Expr.top X₃ ℓ.2.2.2.1.2.1) _
  rw [storedList_mul laws hA, hX.2.2, ← nodeTwist_comp]

/-! ## Expressions read on an equal source word -/

/-- The labels of an expression read on an equal source word, from its labels. -/
def castSourceLab {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h e) := by
  subst h
  exact ℓ

/-- **An expression read on an equal source word** has, at the labels read along, the same value at the lifts (on equal
words), the same top label and the same consistency. -/
theorem castSourceLab_facts (ρ : H) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) :
    HEq (T.unitL laws mat A readers hreaders ρ (SymPlGH.Record.Direct.castSource h e) (castSourceLab h e ℓ))
        (T.unitL laws mat A readers hreaders ρ e ℓ) ∧
      Expr.top (SymPlGH.Record.Direct.castSource h e) (castSourceLab h e ℓ) = Expr.top e ℓ ∧
      (R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
          (SymPlGH.Record.Direct.castSource h e) (castSourceLab h e ℓ) ↔
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ) := by
  subst h
  exact ⟨HEq.rfl, rfl, Iff.rfl⟩

/-- An expression read on an equal source word has, at the labels read along, the value of the expression at the lifts
(on equal words). -/
theorem castSourceLab_unitL (ρ : H) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) :
    HEq (T.unitL laws mat A readers hreaders ρ (SymPlGH.Record.Direct.castSource h e) (castSourceLab h e ℓ))
      (T.unitL laws mat A readers hreaders ρ e ℓ) := by
  subst h
  exact HEq.rfl

/-- An expression read on an equal source word is consistent at the labels read along exactly when it is. -/
theorem castSourceLab_consistent_iff (ρ : H) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (SymPlGH.Record.Direct.castSource h e) (castSourceLab h e ℓ) ↔
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ := by
  subst h
  exact Iff.rfl

/-- An expression read on an equal source word has the top label of the expression at the labels read along. -/
theorem castSourceLab_top {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Expr.top (SymPlGH.Record.Direct.castSource h e) (castSourceLab h e ℓ) = Expr.top e ℓ := by
  subst h
  rfl

/-- Every labelling of an expression read on an equal source word is read along from a labelling of the expression. -/
theorem exists_castSourceLab {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ' : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h e)) :
    ∃ ℓ : Expr.Labels R.Perms readers e, castSourceLab h e ℓ = ℓ' := by
  subst h
  exact ⟨ℓ', rfl⟩

/-- An identity has the value `1` at the lifts at the label `1`. -/
theorem unitL_id_one (hA : TwistLaws R A act) (ρ : H) (w : List (Fin n)) :
    T.unitL laws mat A readers hreaders ρ (Expr.id (S := S) w) 1 = 1 :=
  T.unitL_id hA ρ w 1 rfl

/-! ## Consistent labels from the labels of the arms -/

variable (T act) in
/-- The labels of a tensor product from those of its arms, with the list at the new node that makes them consistent. -/
def tensorLab (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (ℓf : Expr.Labels R.Perms readers f)
    (ℓg : Expr.Labels R.Perms readers g) : Expr.Labels R.Perms readers (Expr.tensor f g) :=
  (Expr.top f ℓf * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top g ℓg), ℓf, ℓg)

variable (T act) in
/-- The labels of a composite from those of its arms, with the list at the new node that makes them consistent. -/
def compLab (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (ℓf : Expr.Labels R.Perms readers f)
    (ℓg : Expr.Labels R.Perms readers g) : Expr.Labels R.Perms readers (Expr.comp f g) :=
  (Expr.top g ℓg * act (nodeTwist T.σ v w ρ) (Expr.top f ℓf), ℓf, ℓg)

theorem tensorLab_consistent (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓf : Expr.Labels R.Perms readers f) (ℓg : Expr.Labels R.Perms readers g)
    (hf : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ v' ρ) f ℓf)
    (hg : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ g ℓg) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g)
      (tensorLab T act ρ f g ℓf ℓg) :=
  ⟨hf, hg, rfl⟩

theorem compLab_consistent (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓf : Expr.Labels R.Perms readers f) (ℓg : Expr.Labels R.Perms readers g)
    (hf : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ f ℓf)
    (hg : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ g ℓg) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp f g)
      (compLab T act ρ f g ℓf ℓg) :=
  ⟨hf, hg, rfl⟩

/-- **The products of matrices equal on equal words are equal on those words.** -/
theorem heq_mul_words {t t' m m' k k' : List (Fin n)} (ht : t = t') (hm : m = m') (hk : k = k')
    {X : Matrix (R.Reg × WordIdx T.dim t) (R.Reg × WordIdx T.dim m) L.K}
    {X' : Matrix (R.Reg × WordIdx T.dim t') (R.Reg × WordIdx T.dim m') L.K}
    {Y : Matrix (R.Reg × WordIdx T.dim m) (R.Reg × WordIdx T.dim k) L.K}
    {Y' : Matrix (R.Reg × WordIdx T.dim m') (R.Reg × WordIdx T.dim k') L.K}
    (hX : HEq X X') (hY : HEq Y Y') : HEq (X * Y) (X' * Y') := by
  subst ht hm hk
  rw [eq_of_heq hX, eq_of_heq hY]

/-! ## Trees of natural coupons of value `1` -/

variable (T mat A) in
/-- **A tree of natural coupons of value `1`** (a tensor product of identities): without readers, its coupons natural at
every right lift, untwisted, of value `1`. -/
def NatOne {u : List (Fin n)} (e : Expr S u u) : Prop :=
  SymPlGH.Record.Direct.ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) e ∧
    Expr.Untwisted T.σ e ∧ Expr.value T.dim mat e = 1

theorem natOne_id (w : List (Fin n)) : NatOne (laws := laws) T mat A (Expr.id (S := S) w) :=
  ⟨trivial, trivial, rfl⟩

theorem natOne_tensor {u u' : List (Fin n)} {f : Expr S u u} {g : Expr S u' u'}
    (hf : NatOne (laws := laws) T mat A f) (hg : NatOne (laws := laws) T mat A g) :
    NatOne (laws := laws) T mat A (Expr.tensor f g) := by
  refine ⟨⟨hf.1, hg.1⟩, ⟨hf.2.1, hg.2.1⟩, ?_⟩
  simp only [Expr.value, hf.2.2, hg.2.2, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

theorem NatOne.unitL_eq_one (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {u : List (Fin n)}
    {e : Expr S u u} (he : NatOne (laws := laws) T mat A e) (ρ : H) (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ) :
    T.unitL laws mat A readers hreaders ρ e ℓ = 1 :=
  unitL_eq_one_of_natural hA hT e he.1 he.2.1 he.2.2 ρ ℓ hc

theorem NatOne.top_eq_one (hA : TwistLaws R A act) {u : List (Fin n)} {e : Expr S u u}
    (he : NatOne (laws := laws) T mat A e) (ρ : H) (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ) : Expr.top e ℓ = 1 :=
  Expr.top_of_isOnes e ℓ (T.isOnes_of_forcedBy readers hA ρ e he.1 ℓ hc)

/-- The labels `1` of a tree of natural coupons. -/
abbrev natLab {u : List (Fin n)} (e : Expr S u u) (he : NatOne (laws := laws) T mat A e) :
    Expr.Labels R.Perms readers e :=
  onesL readers e (forcedTrue_of e he.1)

theorem natLab_consistent (hA : TwistLaws R A act) {u : List (Fin n)} (e : Expr S u u)
    (he : NatOne (laws := laws) T mat A e) (ρ : H) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e (natLab e he) :=
  lcn_onesL (fun t => RecordDatum.act_one_right laws hA t) ρ e _


/-- **The value of a disc at a station depends on its expression only through its value at the lifts**, for two
expressions from one word to equal words. -/
theorem stationRow_eq_of_heq_unitL {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (ρ : H) {u v v' : List (Fin n)} (hv : v = v') (D : Expr S u v) (D' : Expr S u v')
    (μ : Expr.Labels R.Perms readers D) (μ' : Expr.Labels R.Perms readers D')
    (hU : HEq (T.unitL laws mat A readers hreaders ρ D μ) (T.unitL laws mat A readers hreaders ρ D' μ'))
    (tw : TSel readers) (hw : tw.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c =
      stationRow ML T mat A readers hreaders ρ D' μ' tw (hw.trans hv) c := by
  subst hv
  unfold stationRow LiftedLetters.typedVal
  rw [eq_of_heq hU]

/-! ## The expansion of a band regrouped at its outer letter -/

section Band

variable {a b : Fin n} {l r w m : List (Fin n)}

/-- **The expansion of a wrap by a band `x :: X'`**: the read cup `RC` of `x` around the cups `CUP'` of `X'` beside the
empty identity, then the identities `B` of the band and its dual, then the identities of the band around the wrapped
disc `Y`, the source read along `h`. -/
abbrev bandE (RC : Expr S [] [a, b]) (CUP' : Expr S [] m)
    (B : Expr S (([a] ++ l) ++ (r ++ [b])) (([a] ++ l) ++ (r ++ [b]))) (IL : Expr S l l)
    (IR₁ : Expr S (r ++ [b]) (r ++ [b])) (Y : Expr S [] w) (h : ([a] ++ l) ++ (r ++ [b]) = [] ++ ([a] ++ (m ++ [b]))) :
    Expr S ([] ++ []) (([a] ++ l) ++ (w ++ (r ++ [b]))) :=
  Expr.comp (Expr.tensor (Expr.id []) (Expr.comp RC (Expr.tensor (Expr.id [a]) (Expr.tensor CUP' (Expr.id [b])))))
    (SymPlGH.Record.Direct.castSource h
      (Expr.comp B (Expr.tensor (Expr.tensor (Expr.id [a]) IL)
        (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b]))))))

/-- **The expansion of a wrap by the rest `X'` of the band**: its cups beside the empty identity, then the identities
`Bin` of `X'` and its dual, then the identities of `X'` around the wrapped disc. -/
abbrev bandIn (CUP' : Expr S [] m) (Bin : Expr S (l ++ r) (l ++ r)) (IL : Expr S l l) (IR : Expr S r r)
    (Y : Expr S [] w) (h' : l ++ r = [] ++ m) : Expr S [] (l ++ (w ++ r)) :=
  Expr.comp (Expr.tensor (Expr.id []) CUP')
    (SymPlGH.Record.Direct.castSource h' (Expr.comp Bin
      (Expr.tensor IL (Expr.tensor Y IR : Expr S ([] ++ r) (w ++ r)))))

/-- **The gate of the outer letter of a band**: its read cup beside the empty identity, then the identities of the
letter and its dual. -/
abbrev bandG (RC : Expr S [] [a, b]) : Expr S [] ([a] ++ ([] ++ [b])) :=
  Expr.comp (Expr.tensor (Expr.id []) RC)
    (Expr.tensor (Expr.id [a]) (Expr.id [b]) : Expr S [a, b] ([a] ++ ([] ++ [b])))

/-- **The expansion of a band regrouped at its outer letter**: the gate of the letter, then the identities of the
letter and its dual around the expansion `Ein` of the wrap by the rest of the band. -/
abbrev bandF (RC : Expr S [] [a, b]) {v : List (Fin n)} (Ein : Expr S [] v) : Expr S [] ([a] ++ (v ++ [b])) :=
  Expr.comp (bandG RC) (Expr.tensor (Expr.id [a]) (Expr.tensor Ein (Expr.id [b])))

variable (T act) in
/-- **The labels of the regrouped band** from the labels of the read cup, of the inner cups and of the wrapped disc:
the labels `1` at the identities and consistent lists at the new nodes. -/
def bandFLab (ρ : H) (RC : Expr S [] [a, b]) (CUP' : Expr S [] m) (Bin : Expr S (l ++ r) (l ++ r)) (IL : Expr S l l)
    (IR : Expr S r r) (Y : Expr S [] w) (h' : l ++ r = [] ++ m) (nBin : NatOne (laws := laws) T mat A Bin)
    (nIL : NatOne (laws := laws) T mat A IL) (nIR : NatOne (laws := laws) T mat A IR)
    (μRC : Expr.Labels R.Perms readers RC) (μCUP : Expr.Labels R.Perms readers CUP')
    (ℓY : Expr.Labels R.Perms readers Y) :
    Expr.Labels R.Perms readers (bandF RC (bandIn CUP' Bin IL IR Y h')) :=
  compLab T act ρ (bandG RC) (Expr.tensor (Expr.id [a]) (Expr.tensor (bandIn CUP' Bin IL IR Y h') (Expr.id [b])))
    (compLab T act ρ (Expr.tensor (Expr.id []) RC)
      (Expr.tensor (Expr.id [a]) (Expr.id [b]) : Expr S [a, b] ([a] ++ ([] ++ [b])))
      (tensorLab T act ρ (Expr.id []) RC 1 μRC) (tensorLab T act ρ (Expr.id [a]) (Expr.id [b]) 1 1))
    (LiftedLetters.sandLab [a] [b] (bandIn CUP' Bin IL IR Y h')
      (compLab T act (leftLift T.σ [b] ρ) (Expr.tensor (Expr.id []) CUP') _
        (tensorLab T act (leftLift T.σ [b] ρ) (Expr.id []) CUP' 1 μCUP)
        (castSourceLab h' _ (compLab T act (leftLift T.σ [b] ρ) Bin _ (natLab Bin nBin)
          (tensorLab T act (leftLift T.σ [b] ρ) IL (Expr.tensor Y IR) (natLab IL nIL)
            (tensorLab T act (leftLift T.σ [b] ρ) Y IR ℓY (natLab IR nIR) :
              Expr.Labels R.Perms readers (Expr.tensor Y IR : Expr S ([] ++ r) (w ++ r))))))))


/-- **The regrouped labels of a band are consistent**, when those of the expansion are. -/
theorem bandFLab_consistent (hA : TwistLaws R A act) (ρ : H) (RC : Expr S [] [a, b]) (CUP' : Expr S [] m)
    (B : Expr S (([a] ++ l) ++ (r ++ [b])) (([a] ++ l) ++ (r ++ [b]))) (Bin : Expr S (l ++ r) (l ++ r))
    (IL : Expr S l l) (IR : Expr S r r) (IR₁ : Expr S (r ++ [b]) (r ++ [b])) (Y : Expr S [] w)
    (h : ([a] ++ l) ++ (r ++ [b]) = [] ++ ([a] ++ (m ++ [b]))) (h' : l ++ r = [] ++ m)
    (nBin : NatOne (laws := laws) T mat A Bin) (nIL : NatOne (laws := laws) T mat A IL)
    (nIR : NatOne (laws := laws) T mat A IR)
    (μ : Expr.Labels R.Perms readers (bandE RC CUP' B IL IR₁ Y h))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandE RC CUP' B IL IR₁ Y h) μ)
    (ℓR : Expr.Labels R.Perms readers (Expr.comp B (Expr.tensor (Expr.tensor (Expr.id [a]) IL)
      (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b]))))))
    (hR : castSourceLab h _ ℓR = μ.2.2) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandF RC (bandIn CUP' Bin IL IR Y h'))
      (bandFLab T act ρ RC CUP' Bin IL IR Y h' nBin nIL nIR μ.2.1.2.2.2.1 μ.2.1.2.2.2.2.2.2.2.1
        ℓR.2.2.2.2.2.1) := by
  have hR' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ _ ℓR :=
    (castSourceLab_consistent_iff ρ h _ ℓR).mp (by rw [hR]; exact hc.2.1)
  have hY := hR'.2.1.2.1.1
  rw [leftLift_append] at hY
  refine compLab_consistent ρ _ _ _ _ (compLab_consistent ρ _ _ _ _
    (tensorLab_consistent ρ _ _ _ _ rfl hc.1.2.1.1) (tensorLab_consistent ρ _ _ _ _ rfl rfl))
    (T.sandLab_consistent laws hA ρ [a] [b] _ _ (compLab_consistent _ _ _ _ _
      (tensorLab_consistent _ _ _ _ _ rfl hc.1.2.1.2.1.2.1.1)
      ((castSourceLab_consistent_iff _ h' _ _).mpr (compLab_consistent _ _ _ _ _ (natLab_consistent hA Bin nBin _)
        (tensorLab_consistent _ _ _ _ _ (natLab_consistent hA IL nIL _)
          (tensorLab_consistent _ _ _ _ _ hY (natLab_consistent hA IR nIR _)))))))

set_option maxHeartbeats 1600000 in
/-- **The identities of a band around the wrapped disc are, at the lifts, the identities of its outer letter around
the identities of the rest of the band around the disc**, at consistent labels, on equal words. -/
theorem unitL_bandW (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (IL : Expr S l l) (IR : Expr S r r)
    (IR₁ : Expr S (r ++ [b]) (r ++ [b])) (Y : Expr S [] w) (nIL : NatOne (laws := laws) T mat A IL)
    (nIR : NatOne (laws := laws) T mat A IR) (nIR₁ : NatOne (laws := laws) T mat A IR₁)
    (ℓW : Expr.Labels R.Perms readers (Expr.tensor (Expr.tensor (Expr.id [a]) IL)
      (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b])))))
    (hW : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor (Expr.tensor
      (Expr.id [a]) IL) (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b])))) ℓW) :
    HEq (T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.tensor (Expr.id [a]) IL)
        (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b])))) ℓW)
      (T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id [a])
        (Expr.tensor (Expr.tensor IL (Expr.tensor Y IR : Expr S ([] ++ r) (w ++ r))) (Expr.id [b])))
        (LiftedLetters.sandLab [a] [b] _ (tensorLab T act (leftLift T.σ [b] ρ) IL
          (Expr.tensor Y IR : Expr S ([] ++ r) (w ++ r)) (natLab IL nIL)
          (tensorLab T act (leftLift T.σ [b] ρ) Y IR ℓW.2.2.2.1 (natLab IR nIR))))) := by
  have hY := hW.2.1.1
  have hY' := hY
  rw [leftLift_append] at hY'
  -- the identities of the band as plain identities
  have h0 : T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.tensor (Expr.id [a]) IL)
        (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b])))) ℓW =
      T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id ([a] ++ l))
        (Expr.tensor Y (Expr.id (r ++ [b])))) (LiftedLetters.sandLab ([a] ++ l) (r ++ [b]) Y ℓW.2.2.2.1) := by
    refine unitL_tensor_congr hA hT ρ _ _ _ _ ℓW _ hW (T.sandLab_consistent laws hA ρ _ _ Y _ hY) ?_ ?_ ?_
    · rw [(natOne_tensor (natOne_id [a]) nIL).unitL_eq_one hA hT _ _ hW.1]
      exact (unitL_id_one hA _ _).symm
    · have hS0 := T.sandLab_consistent laws hA ρ ([a] ++ l) (r ++ [b]) Y _ hY
      refine unitL_tensor_congr hA hT ρ _ _ _ _ ℓW.2.2 _ hW.2.1 hS0.2.1 rfl ?_ ?_
      · rw [nIR₁.unitL_eq_one hA hT _ _ hW.2.1.2.1]
        exact (unitL_id_one hA _ _).symm
      · rw [nIR₁.top_eq_one hA _ _ hW.2.1.2.1]
        rfl
    · change ℓW.2.2.1 = Expr.top Y ℓW.2.2.2.1
      rw [hW.2.1.2.2, nIR₁.top_eq_one hA _ _ hW.2.1.2.1, RecordDatum.act_one_right laws hA, mul_one]
  rw [h0]
  -- reassociate
  have hN := T.sandLab_consistent laws hA ρ [a] [b] _ _
    (T.sandLab_consistent laws hA (leftLift T.σ [b] ρ) l r Y ℓW.2.2.2.1 hY')
  refine (T.heq_unitL_sandwich_assoc laws hA hT ρ [a] l r [b] rfl rfl Y _
    (T.sandLab_consistent laws hA ρ _ _ Y _ hY) _ hN rfl).trans ?_
  -- the identities of the rest of the band
  refine T.heq_unitL_sandwich laws hA hT ρ [a] [b] rfl rfl _ _ _ _ hN
    (T.sandLab_consistent laws hA ρ [a] [b] _ _ (tensorLab_consistent _ _ _ _ _ (natLab_consistent hA IL nIL _)
      (tensorLab_consistent _ _ _ _ _ hY' (natLab_consistent hA IR nIR _)))) (heq_of_eq ?_) ?_
  · refine unitL_tensor_congr hA hT _ _ _ _ _ _ _ hN.2.1.1
      (tensorLab_consistent _ _ _ _ _ (natLab_consistent hA IL nIL _)
        (tensorLab_consistent _ _ _ _ _ hY' (natLab_consistent hA IR nIR _))) ?_ ?_ ?_
    · exact (unitL_id_one hA _ _).trans (nIL.unitL_eq_one hA hT _ _ (natLab_consistent hA IL nIL _)).symm
    · refine unitL_tensor_congr hA hT _ _ _ _ _ _ _ hN.2.1.1.2.1
        (tensorLab_consistent _ _ _ _ _ hY' (natLab_consistent hA IR nIR _)) rfl ?_ ?_
      · exact (unitL_id_one hA _ _).trans (nIR.unitL_eq_one hA hT _ _ (natLab_consistent hA IR nIR _)).symm
      · exact (nIR.top_eq_one hA ρ _ (natLab_consistent hA IR nIR ρ)).symm
    · show Expr.top Y ℓW.2.2.2.1 = Expr.top Y ℓW.2.2.2.1 *
        act (nodeTwist T.σ [] w (leftLift T.σ r (leftLift T.σ [b] ρ))) (Expr.top IR (natLab IR nIR))
      rw [nIR.top_eq_one hA ρ _ (natLab_consistent hA IR nIR ρ), RecordDatum.act_one_right laws hA, mul_one]
  · show Expr.top Y ℓW.2.2.2.1 = Expr.top IL (natLab IL nIL) *
      act (nodeTwist T.σ l l (leftLift T.σ (w ++ r) (leftLift T.σ [b] ρ))) (Expr.top Y ℓW.2.2.2.1 *
        act (nodeTwist T.σ [] w (leftLift T.σ r (leftLift T.σ [b] ρ))) (Expr.top IR (natLab IR nIR)))
    rw [nIL.top_eq_one hA ρ _ (natLab_consistent hA IL nIL ρ), nIR.top_eq_one hA ρ _ (natLab_consistent hA IR nIR ρ),
      RecordDatum.act_one_right laws hA, mul_one, one_mul, nodeTwist_self, RecordDatum.one_act laws hA]

set_option maxHeartbeats 1600000 in
/-- **The expansion of a band is, at the lifts, the regrouped band** (Lemma 14.51, a whole string wrapping a disc):
at consistent labels of the expansion, its value at the lifts is, on equal words, the value of the gate of the outer
letter followed by the identities of the letter and its dual around the expansion of the wrap by the rest of the band,
at the regrouped labels. -/
theorem unitL_band_regroup (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (RC : Expr S [] [a, b])
    (CUP' : Expr S [] m) (B : Expr S (([a] ++ l) ++ (r ++ [b])) (([a] ++ l) ++ (r ++ [b])))
    (Bin : Expr S (l ++ r) (l ++ r)) (IL : Expr S l l) (IR : Expr S r r) (IR₁ : Expr S (r ++ [b]) (r ++ [b]))
    (Y : Expr S [] w) (h : ([a] ++ l) ++ (r ++ [b]) = [] ++ ([a] ++ (m ++ [b]))) (h' : l ++ r = [] ++ m)
    (nB : NatOne (laws := laws) T mat A B) (nBin : NatOne (laws := laws) T mat A Bin)
    (nIL : NatOne (laws := laws) T mat A IL) (nIR : NatOne (laws := laws) T mat A IR)
    (nIR₁ : NatOne (laws := laws) T mat A IR₁)
    (μ : Expr.Labels R.Perms readers (bandE RC CUP' B IL IR₁ Y h))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandE RC CUP' B IL IR₁ Y h) μ)
    (ℓR : Expr.Labels R.Perms readers (Expr.comp B (Expr.tensor (Expr.tensor (Expr.id [a]) IL)
      (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b]))))))
    (hR : castSourceLab h _ ℓR = μ.2.2) :
    HEq (T.unitL laws mat A readers hreaders ρ (bandE RC CUP' B IL IR₁ Y h) μ)
      (T.unitL laws mat A readers hreaders ρ (bandF RC (bandIn CUP' Bin IL IR Y h'))
        (bandFLab T act ρ RC CUP' Bin IL IR Y h' nBin nIL nIR μ.2.1.2.2.2.1 μ.2.1.2.2.2.2.2.2.2.1
          ℓR.2.2.2.2.2.1)) := by
  have hR' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ _ ℓR :=
    (castSourceLab_consistent_iff ρ h _ ℓR).mp (by rw [hR]; exact hc.2.1)
  have hF := bandFLab_consistent hA ρ RC CUP' B Bin IL IR IR₁ Y h h' nBin nIL nIR μ hc ℓR hR
  rw [T.unitL_comp hA ρ _ _ μ hc, unitL_tensor_nil_left hA hT ρ _ μ.2.1 hc.1, T.unitL_comp hA ρ _ _ _ hc.1.2.1,
    T.unitL_comp hA ρ _ _ _ hF, T.unitL_comp hA ρ _ _ _ hF.1,
    (natOne_tensor (natOne_id [a]) (natOne_id [b])).unitL_eq_one hA hT ρ _ hF.1.2.1,
    unitL_tensor_nil_left hA hT ρ _ _ hF.1.1, Matrix.one_mul, unitL_sandwich_of_comp hA hT ρ [a] [b] _ _ _ hF.2.1,
    Matrix.mul_assoc]
  refine heq_mul_words (by simp only [List.append_assoc]) rfl rfl ?_ (heq_of_eq ?_)
  · -- the identities of the band around the disc, and the rest of the band
    have h1 : HEq (T.unitL laws mat A readers hreaders ρ (SymPlGH.Record.Direct.castSource h
          (Expr.comp B (Expr.tensor (Expr.tensor (Expr.id [a]) IL)
            (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b])))))) μ.2.2)
        (T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.tensor (Expr.id [a]) IL)
          (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b])))) ℓR.2.2) := by
      rw [← hR]
      refine (castSourceLab_unitL ρ h _ ℓR).trans (heq_of_eq ?_)
      rw [T.unitL_comp hA ρ _ _ ℓR hR', nB.unitL_eq_one hA hT ρ _ hR'.1, Matrix.mul_one]
    refine h1.trans ((unitL_bandW hA hT ρ IL IR IR₁ Y nIL nIR nIR₁ ℓR.2.2 hR'.2.1).trans ?_)
    have hC := hF.2.1.2.1.1.2.1
    have hBW := (castSourceLab_consistent_iff _ h' _ _).mp hC
    refine T.heq_unitL_sandwich laws hA hT ρ [a] [b] h' rfl _ _ _ _
      (T.sandLab_consistent (S := S) (mat := mat) (readers := readers) laws hA ρ [a] [b] _ _ hBW.2.1)
      (T.sandLab_consistent (S := S) (mat := mat) (readers := readers) laws hA ρ [a] [b] _ _ hC) ?_ ?_
    · refine HEq.symm ((castSourceLab_unitL _ h' _ _).trans (heq_of_eq ?_))
      rw [T.unitL_comp hA _ _ _ _ hBW]
      erw [nBin.unitL_eq_one hA hT _ _ (natLab_consistent hA Bin nBin _), Matrix.mul_one]
      rfl
    · refine Eq.symm ((castSourceLab_top h' _ _).trans ?_)
      show Expr.top _ _ * act _ (Expr.top Bin (natLab Bin nBin)) = _
      rw [nBin.top_eq_one hA ρ _ (natLab_consistent hA Bin nBin ρ), RecordDatum.act_one_right laws hA, mul_one]
      rfl
  · -- the cups of the rest of the band
    refine congrArg₂ (· * ·) (eq_of_heq (T.heq_unitL_sandwich laws hA hT ρ [a] [b] rfl rfl _ _ _ _ hc.1.2.1.2.1
      (T.sandLab_consistent (S := S) (mat := mat) (readers := readers) laws hA ρ [a] [b] _ _ hF.2.1.2.1.1.1)
      (heq_of_eq (unitL_tensor_nil_left hA hT _ _ _ hF.2.1.2.1.1.1).symm) ?_)) rfl
    show _ = 1 * act (nodeTwist T.σ [] [] _) _
    rw [nodeTwist_self, RecordDatum.one_act laws hA, one_mul]


set_option maxHeartbeats 1600000 in
/-- **Rule 2 at the outer letter of a band** (Lemma 14.51, applied once for each letter from the inside outwards): at
consistent labels of the expansion of a wrap by a band `x :: X'`, the letters of the front being lines, the value at the
station `c` is `Ω` (the map of the wrap with the gate of `x` at its regrouped labels) of the value of the expansion of
the wrap by `X'` (at its regrouped labels) at the image `c₂` of `c` under the matching of the dual letter. -/
theorem stationRow_band_step {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (RC : Expr S [] [a, b])
    (CUP' : Expr S [] m) (B : Expr S (([a] ++ l) ++ (r ++ [b])) (([a] ++ l) ++ (r ++ [b])))
    (Bin : Expr S (l ++ r) (l ++ r)) (IL : Expr S l l) (IR : Expr S r r) (IR₁ : Expr S (r ++ [b]) (r ++ [b]))
    (Y : Expr S [] w) (h : ([a] ++ l) ++ (r ++ [b]) = [] ++ ([a] ++ (m ++ [b]))) (h' : l ++ r = [] ++ m)
    (nB : NatOne (laws := laws) T mat A B) (nBin : NatOne (laws := laws) T mat A Bin)
    (nIL : NatOne (laws := laws) T mat A IL) (nIR : NatOne (laws := laws) T mat A IR)
    (nIR₁ : NatOne (laws := laws) T mat A IR₁)
    (μ : Expr.Labels R.Perms readers (bandE RC CUP' B IL IR₁ Y h))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandE RC CUP' B IL IR₁ Y h) μ)
    (ℓR : Expr.Labels R.Perms readers (Expr.comp B (Expr.tensor (Expr.tensor (Expr.id [a]) IL)
      (Expr.tensor Y IR₁ : Expr S ([] ++ (r ++ [b])) (w ++ (r ++ [b]))))))
    (hR : castSourceLab h _ ℓR = μ.2.2)
    (i : Fin (readers a)) (j : Fin (readers b)) (tX : TSel readers) (htX : tX.letters = l ++ (w ++ r))
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨a, i⟩] ++ (tX ++ [⟨b, j⟩]))
      (leftLift T.σ ([a] ++ ((l ++ (w ++ r)) ++ [b])) ρ), M.isLine x.1)
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [b] ρ) b j] c = some c₂)
    (hw : TSel.letters ([⟨a, i⟩] ++ (tX ++ [⟨b, j⟩])) = ([a] ++ l) ++ (w ++ (r ++ [b]))) :
    stationRow ML T mat A readers hreaders ρ (bandE RC CUP' B IL IR₁ Y h) μ ([⟨a, i⟩] ++ (tX ++ [⟨b, j⟩])) hw c =
      wrapMap ML T mat A readers hreaders
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ [] ρ * 1) ρ (bandG RC)
          (bandFLab T act ρ RC CUP' Bin IL IR Y h' nBin nIL nIR μ.2.1.2.2.2.1 μ.2.1.2.2.2.2.2.2.2.1
            ℓR.2.2.2.2.2.1).2.1 1 1))
        ρ (leftLift T.σ ((l ++ (w ++ r)) ++ [b]) ρ)
        (Expr.top (bandIn CUP' Bin IL IR Y h')
          (bandFLab T act ρ RC CUP' Bin IL IR Y h' nBin nIL nIR μ.2.1.2.2.2.1 μ.2.1.2.2.2.2.2.2.2.1
            ℓR.2.2.2.2.2.1).2.2.2.2.2.1) a b [] i j c c₂
        (stationRow ML T mat A readers hreaders (leftLift T.σ [b] ρ) (bandIn CUP' Bin IL IR Y h')
          (bandFLab T act ρ RC CUP' Bin IL IR Y h' nBin nIL nIR μ.2.1.2.2.2.1 μ.2.1.2.2.2.2.2.2.2.1
            ℓR.2.2.2.2.2.1).2.2.2.2.2.1 tX htX c₂) := by
  rw [stationRow_eq_of_heq_unitL ML ρ (by simp only [List.append_assoc]) _ _ μ _
    (unitL_band_regroup hA hT ρ RC CUP' B Bin IL IR IR₁ Y h h' nB nBin nIL nIR nIR₁ μ hc ℓR hR) _ hw c]
  exact rule2 hA hT ρ a b (bandG RC) (bandIn CUP' Bin IL IR Y h') _
    (bandFLab_consistent hA ρ RC CUP' B Bin IL IR IR₁ Y h h' nBin nIL nIR μ hc ℓR hR) i j tX htX hl c c₂ hc₂
end Band
end SymPlGH.Paper.StepsDiscs
