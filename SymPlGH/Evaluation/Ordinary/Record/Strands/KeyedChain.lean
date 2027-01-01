module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLetters

/-!
# The conditions of a role atom from letters read off its blocks

See Lemma 17.27. When the strand matrix of a role atom at a configuration and a label is the value of
its letters at positions (`posVal`) and its letters are read off from the fibre block at the tags (`ReadOff`, by one
key or by a set of keys), the form of the atom holds (`lform_of_keys`), and a nonzero entry of its program has its
output and input tuples in the supports along the label paths of the law (`lout_one_of_keys`, `lout_two_of_keys`,
`lkill_one_of_keys`, `lkill_two_of_keys`): such an entry is the value at the strand lists of a nonzero entry of the
block, whose coordinates fit the paths. A block vanishes off the law when its nonzero entries satisfy the steps of the
law (`hlaw_of_steps`). The strand lists of tuples of coordinates fitting a label path determine them
(`toListS_tupCoords_injective_fit`) and, on words of one and two letters, are those of coordinates at the labels of the
paths (`toListS_tupCoords_one_fit`, `toListS_tupCoords_two_fit`). A sign of square one in the strand matrix is carried
by the letters (`lform_of_signed_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Letters on real strand coordinates -/

section Letters

variable {G : Type} [DecidableEq G] {n sd : ℕ} (crd : G × Fin n ↪ Fin sd) {K : Type} [Field K]

/-- A nonzero entry of a graded letter at fixed transitions sits at real strand coordinates at those transitions, with
a nonzero entry of the matrix at their indices. -/
theorem exists_of_gradedL_moveL_ne {g' g : G} {M : Matrix (Fin n) (Fin n) K} {y x : Fin sd}
    (h : gradedL crd (moveL g' g M) y x ≠ 0) : ∃ i' i, y = crd (g', i') ∧ x = crd (g, i) ∧ M i' i ≠ 0 := by
  classical
  obtain ⟨h', i', h₀, i, rfl, rfl, hF⟩ := gradedL_ne_zero crd h
  obtain ⟨rfl, rfl⟩ := moveL_ne_zero hF
  refine ⟨i', i, rfl, rfl, ?_⟩
  unfold moveL at hF
  rwa [ite_eq_left ⟨rfl, rfl⟩] at hF

/-- A nonzero entry of a configured letter: the letter is admissible and the entry sits at real strand coordinates at
its transitions, with a nonzero entry of the matrix at their indices. -/
theorem exists_of_cfgL_ne {ok : Prop} [Decidable ok] {g' g : G} {M : Matrix (Fin n) (Fin n) K} {y x : Fin sd}
    (h : cfgL crd ok g' g M y x ≠ 0) : ok ∧ ∃ i' i, y = crd (g', i') ∧ x = crd (g, i) ∧ M i' i ≠ 0 := by
  unfold cfgL at h
  by_cases hok : ok
  · rw [ite_eq_left hok] at h
    exact ⟨hok, exists_of_gradedL_moveL_ne crd h⟩
  · rw [ite_eq_right hok] at h
    exact absurd rfl h

end Letters

/-! ## Strand coordinates determine tuples of coordinates -/

section Tuples

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)

/-- **The strand coordinates of tuples of coordinates fitting a label path determine them** when every letter has a
strand and, at equal labels, the grade and the index tuple of a coordinate of a total fibre determine it. -/
theorem toListS_tupCoords_injective_fit (hpos : ∀ x, 0 < s x)
    (htotL : ∀ x (t t' : Fin (pdim Φ σ x)), coordLabels Φ σ x t = coordLabels Φ σ x t' →
      grT Φ σ gr x t = grT Φ σ gr x t' → tupT Φ σ s tup x t = tupT Φ σ s tup x t' → t = t') :
    ∀ (w : List (Fin n)) (q : Path J₀ w) (o o' : WordIdx (pdim Φ σ) w), LabelsFit Φ σ w q o →
      LabelsFit Φ σ w q o' →
      toListS s w (tupCoords Φ σ crd s gr tup w o) = toListS s w (tupCoords Φ σ crd s gr tup w o') → o = o'
  | [], _, _, _, _, _, _ => Subsingleton.elim _ _
  | x :: w, q, o, o', ho, ho', h => by
    rw [toListS_tupCoords_cons, toListS_tupCoords_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have hf := List.ofFn_injective h1
    have hj : ∀ j, grT Φ σ gr x o.1 = grT Φ σ gr x o'.1 ∧ tupT Φ σ s tup x o.1 j = tupT Φ σ s tup x o'.1 j :=
      fun j => Prod.mk.inj (crd.injective (congrFun hf j))
    have ht : tupT Φ σ s tup x o.1 = tupT Φ σ s tup x o'.1 := funext fun j => (hj j).2
    exact Prod.ext (htotL x _ _ (ho.1.trans ho'.1.symm) (hj ⟨0, hpos x⟩).1 ht)
      (toListS_tupCoords_injective_fit hpos htotL w (fun i => q i.succ) o.2 o'.2 ho.2 ho'.2 h2)

/-- **The strand coordinates of a tuple fitting a path on a word of two letters**: the two coordinates of the total
fibres, at the consecutive labels of the path. -/
theorem toListS_tupCoords_two_fit {w : List (Fin n)} (x x' : Fin n) (hw : w = [x, x']) (o : WordIdx (pdim Φ σ) w)
    (q : Path J₀ w) (hq : LabelsFit Φ σ w q o) :
    ∃ (t₁ : Fin (pdim Φ σ x)) (t₂ : Fin (pdim Φ σ x')),
      toListS s w (tupCoords Φ σ crd s gr tup w o) =
        List.ofFn (fun j => crd (grT Φ σ gr x t₁, tupT Φ σ s tup x t₁ j)) ++
          List.ofFn (fun j => crd (grT Φ σ gr x' t₂, tupT Φ σ s tup x' t₂ j)) ∧
      coordLabels Φ σ x t₁ = (lab q 0, lab q 1) ∧ coordLabels Φ σ x' t₂ = (lab q 1, lab q 2) := by
  subst hw
  obtain ⟨t₁, t₂, u⟩ := o
  obtain ⟨h1, h2, -⟩ := hq
  refine ⟨t₁, t₂, ?_, ?_, ?_⟩
  · rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil]
  · rw [h1]
    simp [lab]
  · rw [h2]
    simp only [lab, List.length_cons, List.length_nil]
    rfl

/-- **The strand coordinates of a tuple fitting a path on a word of one letter.** -/
theorem toListS_tupCoords_one_fit {w : List (Fin n)} (x : Fin n) (hw : w = [x]) (o : WordIdx (pdim Φ σ) w)
    (p : Path J₀ w) (hp : LabelsFit Φ σ w p o) :
    ∃ t : Fin (pdim Φ σ x),
      toListS s w (tupCoords Φ σ crd s gr tup w o) = List.ofFn (fun j => crd (grT Φ σ gr x t, tupT Φ σ s tup x t j)) ∧
      coordLabels Φ σ x t = (lab p 0, lab p 1) := by
  subst hw
  obtain ⟨t, u⟩ := o
  obtain ⟨h1, -⟩ := hp
  refine ⟨t, ?_, ?_⟩
  · rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil]
  · rw [h1]
    simp [lab]

end Tuples

/-! ## The form and the supports of a role atom -/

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

omit [Fintype G] in
/-- **The form of an atom from letters read off its blocks** (Lemma 17.27): when the strand matrix of the atom at a
configuration and a label is the value of letters `Ms` at positions (`hU`), the letters are read off (`ReadOff`) from
the block `Bc` of the configuration and the label of the left face (`hread`), which is the fibre block of the atom at
the tags where the law holds (`hBc`) and vanishes off the law (`hlaw`), the nonzero entries fit the label paths of the
law (`hfit`), and at equal labels the grade and the index tuple of a coordinate of a total fibre determine it
(`htotL`), the form of the atom holds in the frames on index tuples. -/
theorem lform_of_keys [NeZero n] (a : RefAtom (withReaders T.signature)) {kt : ℕ}
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    {m : ℕ} (cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : Fin d → Fin d → Fin d → J₀ → Fin m → Matrix (Fin n) (Fin n) Lp.K)
    (hU : ∀ (t : Fin kt → Fin d) (l : J₀) (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)),
      atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a
          (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
        posVal (cond (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
            (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 l) pos
          (Ms (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
            (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 l)
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (cond v v₁ v₂ l) pos (Ms v v₁ v₂ l) (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      tagBlock (e := e) legs idx Ψ a t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
          (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
          (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) a (kt := kt) Fr legs idx Ψ := by
  have hinjS := toListS_tupCoords_injective_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup Fr.pos htotL
  refine lform_of_units ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par a Fr tup hB legs idx Ψ
    (fun t l ys xs => posVal (cond (refConfig (List.ofFn t, List.ofFn t) a.2).1
      (refConfig (List.ofFn t, List.ofFn t) a.2).2.1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 l) pos
      (Ms (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
        (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 l) ys xs) hU hlaw fun t p q hl o i ho hi => ?_
  rw [hBc t p q hl]
  exact block_eq_of_readOff (hread _ _ _ _) (fun o o' => hinjS _ q o o') (fun i i' => hinjS _ p i i')
    (hfit t p q hl) o i ho hi

omit [Fintype G] in
/-- **The form of an atom with a sign from letters read off its blocks** (Lemma 17.27): as `lform_of_keys`, when the
strand matrix of the atom is a sign of the strand lists, of square one, times the value of the letters at positions
(`hU`), and the letters are read off from the block multiplied entrywise by the sign (`hread`). -/
theorem lform_of_signed_keys [NeZero n] (a : RefAtom (withReaders T.signature)) {kt : ℕ}
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    {m : ℕ} (cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : Fin d → Fin d → Fin d → J₀ → Fin m → Matrix (Fin n) (Fin n) Lp.K)
    (sg : List (Fin sd) → List (Fin sd) → Lp.K) (hsg : ∀ ys xs, sg ys xs * sg ys xs = 1)
    (hU : ∀ (t : Fin kt → Fin d) (l : J₀) (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)),
      atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a
          (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
        sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
            (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) *
          posVal (cond (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
              (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 l) pos
            (Ms (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
              (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 l)
            (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
            (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (cond v v₁ v₂ l) pos (Ms v v₁ v₂ l)
      (fun o i => κ (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      tagBlock (e := e) legs idx Ψ a t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
          (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
          (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) a (kt := kt) Fr legs idx Ψ := by
  have hinjS := toListS_tupCoords_injective_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup Fr.pos htotL
  refine lform_of_units ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par a Fr tup hB legs idx Ψ
    (fun t l ys xs => sg ys xs * posVal (cond (refConfig (List.ofFn t, List.ofFn t) a.2).1
      (refConfig (List.ofFn t, List.ofFn t) a.2).2.1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 l) pos
      (Ms (refConfig (List.ofFn t, List.ofFn t) a.2).1 (refConfig (List.ofFn t, List.ofFn t) a.2).2.1
        (refConfig (List.ofFn t, List.ofFn t) a.2).2.2 l) ys xs) hU hlaw fun t p q hl o i ho hi => ?_
  rw [hBc t p q hl, map_mul]
  have hB' := block_eq_of_readOff (hread _ _ _ _) (fun o o' => hinjS _ q o o') (fun i i' => hinjS _ p i i')
    (fun o i h => hfit t p q hl o i (right_ne_zero_of_mul h)) o i ho hi
  rw [← hB', ← mul_assoc, ← map_mul, hsg, map_one, one_mul]

omit [Fintype G] in
/-- **The output condition of a role atom with a one-letter output word from letters read off its blocks**: when a
nonzero entry of the program at the label of the left face is a nonzero value of the letters (`hker`), a nonzero value
of the letters comes from a nonzero entry of the block of the configuration (`hex`), and the nonzero entries of the
block fit the label paths of the law (`hfit`), the output tuple of the entry is in the support along the output
path. -/
theorem lout_one_of_keys (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (a' : Fin T.letters) (g' : (Fin kt → Fin d) → J₀ → G)
    (hout : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [a']) (hpos : 0 < sOf ρ a')
    {m : ℕ} (cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : Fin d → Fin d → Fin d → J₀ → Fin m → Matrix (Fin n) (Fin n) Lp.K)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) ℂ)
    (hex : ∀ v v₁ v₂ l ys xs, posVal (cond v v₁ v₂ l) pos (Ms v v₁ v₂ l) ys xs ≠ 0 →
      ∃ o i, Bc v v₁ v₂ l o i ≠ 0 ∧ toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) = ys ∧
        toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) = xs)
    (hker : ∀ (t : Fin kt → Fin d) (l : J₀) (ι' : Fin (sOf ρ a') → Fin n) (xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l) k t
        refs) (digits (sOf ρ) a' (trCoord crd (g' t l) ι')) xs) ≠ 0 →
      posVal (cond (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l) pos
        (Ms (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l)
        (digits (sOf ρ) a' (trCoord crd (g' t l) ι')) xs ≠ 0)
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
        p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) k (kt := kt) refs Fr a' g' := by
  intro t p q hl ι' xs hk
  have hv := hker t (p 0) ι' xs hk
  obtain ⟨o, i, hne, hy, -⟩ := hex _ _ _ _ _ _ hv
  obtain ⟨hfq, -⟩ := hfit t p q hl o i hne
  obtain ⟨t₁, hdec, hl1⟩ := toListS_tupCoords_one_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup a' hout o q hfq
  rw [hdec, digits_trCoord] at hy
  have hf := List.ofFn_injective hy
  have hj : ∀ j, grT Φ (someL σ') Fr.gr a' t₁ = g' t (p 0) ∧ tupT Φ (someL σ') (sOf ρ) tup a' t₁ j = ι' j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf j))
  rw [← (Prod.mk.inj hl1).1, ← (Prod.mk.inj hl1).2, hsp]
  exact ⟨((totEquiv Φ (someL σ') a').symm t₁).2, (hj ⟨0, hpos⟩).1, funext fun j => (hj j).2⟩

omit [Fintype G] in
/-- **The output condition of a role atom with a two-letter output word from letters read off by keys.** -/
theorem lout_two_of_keys (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (a b : Fin T.letters) (g₁ g₂ : (Fin kt → Fin d) → J₀ → G)
    (hout : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [a, b]) (hposa : 0 < sOf ρ a)
    (hposb : 0 < sOf ρ b)
    {m : ℕ} (cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : Fin d → Fin d → Fin d → J₀ → Fin m → Matrix (Fin n) (Fin n) Lp.K)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) ℂ)
    (hex : ∀ v v₁ v₂ l ys xs, posVal (cond v v₁ v₂ l) pos (Ms v v₁ v₂ l) ys xs ≠ 0 →
      ∃ o i, Bc v v₁ v₂ l o i ≠ 0 ∧ toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) = ys ∧
        toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) = xs)
    (hker : ∀ (t : Fin kt → Fin d) (l : J₀) (ι₁ : Fin (sOf ρ a) → Fin n) (ι₂ : Fin (sOf ρ b) → Fin n)
      (xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l) k t
        refs) (digits (sOf ρ) a (trCoord crd (g₁ t l) ι₁) ++ digits (sOf ρ) b (trCoord crd (g₂ t l) ι₂)) xs) ≠ 0 →
      posVal (cond (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l) pos
        (Ms (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l)
        (digits (sOf ρ) a (trCoord crd (g₁ t l) ι₁) ++ digits (sOf ρ) b (trCoord crd (g₂ t l) ι₂)) xs ≠ 0)
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
        p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) k (kt := kt) refs Fr a b g₁ g₂ := by
  intro t p q hl ι₁ ι₂ xs hk
  have hv := hker t (p 0) ι₁ ι₂ xs hk
  obtain ⟨o, i, hne, hy, -⟩ := hex _ _ _ _ _ _ hv
  obtain ⟨hfq, -⟩ := hfit t p q hl o i hne
  obtain ⟨t₁, t₂, hdec, hl1, hl2⟩ := toListS_tupCoords_two_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup a b hout o q hfq
  rw [hdec, digits_trCoord, digits_trCoord] at hy
  obtain ⟨h1, h2⟩ := List.append_inj hy (by simp)
  have hf1 := List.ofFn_injective h1
  have hf2 := List.ofFn_injective h2
  have hj1 : ∀ j, grT Φ (someL σ') Fr.gr a t₁ = g₁ t (p 0) ∧ tupT Φ (someL σ') (sOf ρ) tup a t₁ j = ι₁ j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf1 j))
  have hj2 : ∀ j, grT Φ (someL σ') Fr.gr b t₂ = g₂ t (p 0) ∧ tupT Φ (someL σ') (sOf ρ) tup b t₂ j = ι₂ j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf2 j))
  refine ⟨?_, ?_⟩
  · rw [← (Prod.mk.inj hl1).1, ← (Prod.mk.inj hl1).2, hsp]
    exact ⟨((totEquiv Φ (someL σ') a).symm t₁).2, (hj1 ⟨0, hposa⟩).1, funext fun j => (hj1 j).2⟩
  · rw [← (Prod.mk.inj hl2).1, ← (Prod.mk.inj hl2).2, hsp]
    exact ⟨((totEquiv Φ (someL σ') b).symm t₂).2, (hj2 ⟨0, hposb⟩).1, funext fun j => (hj2 j).2⟩

omit [Fintype G] in
/-- **The input condition of a role atom with a one-letter input word from letters read off by keys.** -/
theorem lkill_one_of_keys (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (a : Fin T.letters) (g : (Fin kt → Fin d) → J₀ → G)
    (hin : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [a]) (hpos : 0 < sOf ρ a)
    {m : ℕ} (cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : Fin d → Fin d → Fin d → J₀ → Fin m → Matrix (Fin n) (Fin n) Lp.K)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) ℂ)
    (hex : ∀ v v₁ v₂ l ys xs, posVal (cond v v₁ v₂ l) pos (Ms v v₁ v₂ l) ys xs ≠ 0 →
      ∃ o i, Bc v v₁ v₂ l o i ≠ 0 ∧ toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) = ys ∧
        toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) = xs)
    (hker : ∀ (t : Fin kt → Fin d) (l : J₀) (ι' : Fin (sOf ρ a) → Fin n) (ys : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l) k t
        refs) ys (digits (sOf ρ) a (trCoord crd (g t l) ι'))) ≠ 0 →
      posVal (cond (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l) pos
        (Ms (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l)
        ys (digits (sOf ρ) a (trCoord crd (g t l) ι')) ≠ 0)
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
        p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) k (kt := kt) refs Fr a g := by
  intro t p q hl ι' ys hk
  have hv := hker t (p 0) ι' ys hk
  obtain ⟨o, i, hne, -, hx⟩ := hex _ _ _ _ _ _ hv
  obtain ⟨-, hfp⟩ := hfit t p q hl o i hne
  obtain ⟨t₀, hdec, hl0⟩ := toListS_tupCoords_one_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup a hin i p hfp
  rw [hdec, digits_trCoord] at hx
  have hf := List.ofFn_injective hx
  have hj : ∀ j, grT Φ (someL σ') Fr.gr a t₀ = g t (p 0) ∧ tupT Φ (someL σ') (sOf ρ) tup a t₀ j = ι' j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf j))
  rw [← (Prod.mk.inj hl0).1, ← (Prod.mk.inj hl0).2, hsp]
  exact ⟨((totEquiv Φ (someL σ') a).symm t₀).2, (hj ⟨0, hpos⟩).1, funext fun j => (hj j).2⟩

omit [Fintype G] in
/-- **The input condition of a role atom with a two-letter input word from letters read off by keys.** -/
theorem lkill_two_of_keys (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (a b : Fin T.letters) (ga gb : (Fin kt → Fin d) → J₀ → G)
    (hin : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [a, b]) (hposa : 0 < sOf ρ a)
    (hposb : 0 < sOf ρ b)
    {m : ℕ} (cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : Fin d → Fin d → Fin d → J₀ → Fin m → Matrix (Fin n) (Fin n) Lp.K)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) ℂ)
    (hex : ∀ v v₁ v₂ l ys xs, posVal (cond v v₁ v₂ l) pos (Ms v v₁ v₂ l) ys xs ≠ 0 →
      ∃ o i, Bc v v₁ v₂ l o i ≠ 0 ∧ toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) = ys ∧
        toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) = xs)
    (hker : ∀ (t : Fin kt → Fin d) (l : J₀) (ιa : Fin (sOf ρ a) → Fin n) (ιb : Fin (sOf ρ b) → Fin n)
      (ys : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l) k t
        refs) ys (digits (sOf ρ) a (trCoord crd (ga t l) ιa) ++ digits (sOf ρ) b (trCoord crd (gb t l) ιb))) ≠ 0 →
      posVal (cond (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l) pos
        (Ms (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l)
        ys (digits (sOf ρ) a (trCoord crd (ga t l) ιa) ++ digits (sOf ρ) b (trCoord crd (gb t l) ιb)) ≠ 0)
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
        p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) k (kt := kt) refs Fr a b ga gb := by
  intro t p q hl ιa ιb ys hk
  have hv := hker t (p 0) ιa ιb ys hk
  obtain ⟨o, i, hne, -, hx⟩ := hex _ _ _ _ _ _ hv
  obtain ⟨-, hfp⟩ := hfit t p q hl o i hne
  obtain ⟨t₁, t₂, hdec, hl1, hl2⟩ := toListS_tupCoords_two_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup a b hin i p hfp
  rw [hdec, digits_trCoord, digits_trCoord] at hx
  obtain ⟨h1, h2⟩ := List.append_inj hx (by simp)
  have hf1 := List.ofFn_injective h1
  have hf2 := List.ofFn_injective h2
  have hj1 : ∀ j, grT Φ (someL σ') Fr.gr a t₁ = ga t (p 0) ∧ tupT Φ (someL σ') (sOf ρ) tup a t₁ j = ιa j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf1 j))
  have hj2 : ∀ j, grT Φ (someL σ') Fr.gr b t₂ = gb t (p 0) ∧ tupT Φ (someL σ') (sOf ρ) tup b t₂ j = ιb j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf2 j))
  refine ⟨?_, ?_⟩
  · rw [← (Prod.mk.inj hl1).1, ← (Prod.mk.inj hl1).2, hsp]
    exact ⟨((totEquiv Φ (someL σ') a).symm t₁).2, (hj1 ⟨0, hposa⟩).1, funext fun j => (hj1 j).2⟩
  · rw [← (Prod.mk.inj hl2).1, ← (Prod.mk.inj hl2).2, hsp]
    exact ⟨((totEquiv Φ (someL σ') b).symm t₂).2, (hj2 ⟨0, hposb⟩).1, funext fun j => (hj2 j).2⟩

omit [Fintype G] [DecidableEq G] in
/-- **A block vanishes off the law when its nonzero entries satisfy the steps of the law** (Lemma 17.27): at an atom
with at most one free output letter, a nonzero entry of the fibre block at the tags, at coordinates fitting two label
paths with common ends whose labels step by the constraints of the atom, makes the paths admissible, so the block
vanishes wherever the law fails. -/
theorem hlaw_of_steps (a : RefAtom (withReaders T.signature)) {kt : ℕ}
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (hu : ∀ t : Fin kt → Fin d,
      ((atomCs lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a).2.filter Option.isNone).length ≤ 1)
    (hl : ∀ t : Fin kt → Fin d, (atomCs lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a).2.length =
      ((withReaders T.signature).output a.1).length)
    (hsteps : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i ≠ 0 →
        StepsOK (atomCs lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a).1 (lab p) ∧
          StepsOK (atomCs lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a).2 (lab q)) :
    ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i = 0 := by
  intro t p q hE hlaw o i ho hi
  by_contra hne
  obtain ⟨hs1, hs2⟩ := hsteps t p q hE o i ho hi hne
  exact hlaw ((fibreLaw_eq_some (hu := hu t) (hl := hl t) (p := p) (q := q)).2 ⟨hE.1, hE.2, hs1, hs2⟩)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
