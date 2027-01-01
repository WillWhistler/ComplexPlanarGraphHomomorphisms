module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedChain

/-!
# The readers from letters read off by keys

See Lemma 17.27. The value of a reader with letters at the transition of its tag is the product of its
letters at the strands (`readerVal_eq_posVal`), and the condition and the positions determine the strand lists
(`readerPos_det`). With letters read off by keys from its block, the form of a reader atom holds
(`reader_lform_of_keys`), its block vanishes off the law when its nonzero entries step the labels by its tag
(`reader_hlaw_of_steps`), and a nonzero entry of the tensor product of its letters has its index tuples in the
support at the label and its step by the transition (`reader_supp_of_keys`): every letter is nonzero at keys of nonzero
entries of the block, which are keyed at the carrier (`exists_of_keyLetters_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Condition and positions -/

section Positions

variable {G : Type} {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)

/-- **The condition of a reader at strand coordinates**: both strand lists have `s` strands, every strand at `g`. -/
def ReaderCond (g : G) (s : ℕ) (ys xs : List (Fin sd)) : Prop :=
  ys.length = s ∧ xs.length = s ∧
    ∀ j : Fin s, ys.getD j 0 = crd (g, crdAt crd ys j) ∧ xs.getD j 0 = crd (g, crdAt crd xs j)

/-- **The positions of the letters of a reader**: the letter of a strand from the strand of the input to that of the
output. -/
def readerPos (s : ℕ) (j : Fin s) (ys xs : List (Fin sd)) : Fin n × Fin n := (crdAt crd ys j, crdAt crd xs j)

/-- The value of a reader on lists of its length is the value of its letters at their positions. -/
theorem readerVal_eq_posVal [DecidableEq G] {K : Type} [Field K] (g : G) (D : Fin 4 → Matrix (Fin n) (Fin n) K)
    (s : ℕ) (ys xs : List (Fin sd)) (hy : ys.length = s) (hx : xs.length = s) :
    readerVal crd g D s ys xs =
      posVal (ReaderCond crd g s) (readerPos crd s) (fun j => D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) ys xs := by
  unfold readerVal posVal
  by_cases h : ReaderCond crd g s ys xs
  · rw [ite_eq_left h]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ite_eq_left (h.2.2 j)]
    rfl
  · rw [ite_eq_right h]
    have hj : ∃ j : Fin s, ¬ (ys.getD j 0 = crd (g, crdIdx crd (ys.getD j 0)) ∧
        xs.getD j 0 = crd (g, crdIdx crd (xs.getD j 0))) := by
      by_contra hc
      push Not at hc
      exact h ⟨hy, hx, hc⟩
    obtain ⟨j, hj⟩ := hj
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- The condition and the positions of a reader determine the strand lists. -/
theorem readerPos_det (g : G) (s : ℕ) (ys xs ys' xs' : List (Fin sd)) (h : ReaderCond crd g s ys xs)
    (h' : ReaderCond crd g s ys' xs') (hp : ∀ j, readerPos crd s j ys xs = readerPos crd s j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx, hj⟩ := h
  obtain ⟨hy', hx', hj'⟩ := h'
  constructor
  · refine List.ext_getElem (hy.trans hy'.symm) fun j h1 h2 => ?_
    have e1 := (hj ⟨j, hy ▸ h1⟩).1
    have e2 := (hj' ⟨j, hy' ▸ h2⟩).1
    rw [List.getD_eq_getElem _ _ h1] at e1
    rw [List.getD_eq_getElem _ _ h2] at e2
    rw [e1, e2, show crdAt crd ys j = crdAt crd ys' j from congrArg Prod.fst (hp ⟨j, hy ▸ h1⟩)]
  · refine List.ext_getElem (hx.trans hx'.symm) fun j h1 h2 => ?_
    have e1 := (hj ⟨j, hx ▸ h1⟩).2
    have e2 := (hj' ⟨j, hx' ▸ h2⟩).2
    rw [List.getD_eq_getElem _ _ h1] at e1
    rw [List.getD_eq_getElem _ _ h2] at e2
    rw [e1, e2, show crdAt crd xs j = crdAt crd xs' j from congrArg Prod.snd (hp ⟨j, hx ▸ h1⟩)]

/-- An entry of a list of strand coordinates given by a function. -/
theorem getD_ofFn_crd {s : ℕ} (f : Fin s → Fin sd) (j : Fin s) : (List.ofFn f).getD j 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The index of a strand of a list of strand coordinates at one transition. -/
theorem crdAt_ofFn {s : ℕ} (h : G) (τ : Fin s → Fin n) (j : Fin s) :
    crdAt crd (List.ofFn fun k => crd (h, τ k)) j = τ j := by
  simp only [crdAt]
  rw [getD_ofFn_crd, crdIdx_crd]

/-- The labels of a path on a word of one letter through two labels. -/
theorem lab_twoPath {m : ℕ} {w : List (Fin m)} (hw : w.length = 1) {Λ : Type} (a b : Λ) :
    lab (fun k => if (k : ℕ) = 0 then a else b : Path Λ w) 0 = a ∧
      lab (fun k => if (k : ℕ) = 0 then a else b : Path Λ w) 1 = b := by
  refine ⟨?_, ?_⟩
  · unfold lab
    rw [dite_eq_left (by omega)]
    simp
  · unfold lab
    rw [dite_eq_left (by omega)]
    simp

end Positions

/-! ## The readers -/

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
/-- **The form of a reader atom from letters read off by keys** (Lemma 17.27): when the letters of the reader at a
tag and a label vanish off one transition `rt` (`hdiag`; on `A` the transition of the tag, on a typed `X` that of its
frame) and are, at that transition, read off by keys from the block `Bc` of the tag and the label of the left face
(`hlet`), which is the fibre block of the reader at the tags where the law holds
(`hBc`) and vanishes off the law (`hlaw`), the form of the reader atom holds. -/
theorem reader_lform_of_keys [NeZero n] (x : Fin T.letters) {kt : ℕ} (t₀ : ℕ)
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
    (c : Fin (sOf ρ x)) (rt : Fin d → J₀ → G)
    (Bc : Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) ℂ)
    (hdiag : ∀ (l : J₀) j v h, h ≠ rt v l → frRL (.reader x j) v h l = 0)
    (hlet : ∀ v l (j : Fin (sOf ρ x)), frRL (.reader x ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) v (rt v l) l =
      keyLetters κ (readerPos crd (sOf ρ x)) c (fun o i => Bc v l o i)
        (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) j)
    (hpat : ∀ v l o i, Bc v l o i ≠ 0 →
      ReaderCond crd (rt v l) (sOf ρ x) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hkey : ∀ v l, KeyedBy (· = c) (readerPos crd (sOf ρ x)) (fun o i => Bc v l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hincl : ∀ v l o i, ∃ c', κ c' = Bc v l o i)
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
      (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.natAdd T.signature.coupons x, readerRefs t₀) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.natAdd T.signature.coupons x, readerRefs t₀) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
      (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.natAdd T.signature.coupons x, readerRefs t₀) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
      (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))), EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.natAdd T.signature.coupons x, readerRefs t₀) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.natAdd T.signature.coupons x, readerRefs t₀) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.natAdd T.signature.coupons x, readerRefs t₀) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v _ _ l => ReaderCond crd (rt v l) (sOf ρ x)) (readerPos crd (sOf ρ x))
    (fun v _ _ l j => frRL (.reader x ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) v (rt v l) l)
    (fun t l o i => by
      have hR : ∀ (j : Fin 4) (h : G), frRL (.reader x j) (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 h l =
          if h = rt (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l then
            frRL (.reader x j) (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1
              (rt (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l) l else 0 := by
        intro j h
        by_cases hh : h = rt (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l
        · rw [ite_eq_left hh, hh]
        · rw [ite_eq_right hh]
          exact hdiag l j _ h hh
      rw [reader_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par x t t₀ l _ _ hR Fr tup o i]
      obtain ⟨h₁, js, hy⟩ := toListS_tupCoords_single Φ (someL σ') crd (sOf ρ) Fr.gr tup x
        (withReaders_output_reader T.signature x) o
      obtain ⟨h₂, is, hx⟩ := toListS_tupCoords_single Φ (someL σ') crd (sOf ρ) Fr.gr tup x
        (withReaders_input_reader T.signature x) i
      exact readerVal_eq_posVal crd _ _ _ _ _ (by rw [hy, List.length_ofFn]) (by rw [hx, List.length_ofFn]))
    (fun v _ _ l => Bc v l)
    (fun v _ _ l => ReadOff.of_eq (funext (hlet v l))
      (keyLetters_readOff κ (readerPos_det crd (rt v l) (sOf ρ x)) (hpat v l) (hkey v l) (hincl v l)))
    hBc hfit hlaw

omit [Fintype G] in
/-- **A block of a reader of a sort letter vanishes off the law** when its nonzero entries, at coordinates fitting two
label paths with common ends, step both paths by the tag of the reader. -/
theorem reader_hlaw_of_steps (x : Fin T.letters) (hx : IsSortT ρ x) {kt : ℕ} (t₀ : ℕ)
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (hsteps : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
      (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))), EndsAgree p q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.natAdd T.signature.coupons x, readerRefs t₀) t p o i ≠ 0 →
        lab p 1 = tagTr (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 • lab p 0 ∧
          lab q 1 = tagTr (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 • lab q 0) :
    ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
      (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))), EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.natAdd T.signature.coupons x, readerRefs t₀) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.natAdd T.signature.coupons x, readerRefs t₀) t p o i = 0 := by
  have hcs : ∀ t : Fin kt → Fin d, atomCs lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.natAdd T.signature.coupons x, readerRefs t₀) =
      ([some (tagSteps tagTr (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1)],
        [some (tagSteps tagTr (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1)]) := by
    intro t
    rw [atomCs_reader]
    unfold readerCs
    rw [ite_eq_left hx]
  refine hlaw_of_steps (tagTr := tagTr) (lineR := lineR) (ρ := ρ) (roleOf := roleOf) _ legs idx Ψ
    (fun t => by rw [hcs]; simp) (fun t => by rw [hcs, withReaders_output_reader]; rfl)
    fun t p q hE o i ho hi hne => ?_
  obtain ⟨h1, h2⟩ := hsteps t p q hE o i ho hi hne
  rw [hcs]
  refine ⟨?_, ?_⟩
  · simp only [StepsOK, Option.some.injEq, and_true]
    rintro _ rfl
    rw [tagSteps_smul]
    exact h1
  · simp only [StepsOK, Option.some.injEq, and_true]
    rintro _ rfl
    rw [tagSteps_smul]
    exact h2

omit [Fintype G] in
/-- **The supports of a reader from letters read off by keys** (Lemma 17.27): when the letters of the reader at a tag
and a label are read off by keys at the transition `rt` (`hlet`) and the nonzero entries of the block of the reader
fit the path from the label to its step by the tag (`hfit`), a nonzero entry of the tensor product of the letters of
the reader at that transition has its index tuples in the support at the label and its step by the tag. -/
theorem reader_supp_of_keys [NeZero n] (x : Fin T.letters) (hsx : 0 < sOf ρ x) {kt : ℕ} (t₀ : ℕ)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (c : Fin (sOf ρ x)) (rt : Fin d → J₀ → G)
    (Bc : Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) ℂ)
    (hlet : ∀ v l (j : Fin (sOf ρ x)), frRL (.reader x ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) v (rt v l) l =
      keyLetters κ (readerPos crd (sOf ρ x)) c (fun o i => Bc v l o i)
        (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) j)
    (hpat : ∀ v l o i, Bc v l o i ≠ 0 →
      ReaderCond crd (rt v l) (sOf ρ x) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hkey : ∀ v l, KeyedBy (· = c) (readerPos crd (sOf ρ x)) (fun o i => Bc v l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ v l o i, Bc v l o i ≠ 0 →
      LabelsFit Φ (someL σ') _ (fun k => if (k : ℕ) = 0 then l else tagTr v • l :
        Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))) o ∧
      LabelsFit Φ (someL σ') _ (fun k => if (k : ℕ) = 0 then l else tagTr v • l :
        Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) i) :
    ∀ (t : Fin kt → Fin d) (l : J₀) (ι' ι : Fin (sOf ρ x) → Fin n),
      tensorIdx (readerMatsAt ρ (frRAt frRL l) κ x (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀))
          (rt (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l)) ι' ι ≠ 0 →
        Fr.sp x l ((cfgTr tagTr t (readerRefs t₀)).1 • l) (rt (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1
          l)
            ι' ∧
          Fr.sp x l ((cfgTr tagTr t (readerRefs t₀)).1 • l) (rt
            (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l)
            ι := by
  intro t l ι' ι hk
  rw [tensorIdx, Matrix.of_apply] at hk
  have hall : ∀ j, keyLetters κ (readerPos crd (sOf ρ x)) c
      (fun o i => Bc (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) j (ι' j) (ι j) ≠ 0 := by
    intro j
    have h1 := Finset.prod_ne_zero_iff.1 hk j (Finset.mem_univ _)
    rw [← hlet]
    exact (map_ne_zero κ).1 h1
  obtain ⟨o, i, hne, hpos⟩ := exists_of_keyLetters_ne κ (hkey _ l) hall
  obtain ⟨-, -, hgr⟩ := hpat _ l o i hne
  obtain ⟨hfo, hfi⟩ := hfit _ l o i hne
  obtain ⟨t₁, hdec1, hl1⟩ := toListS_tupCoords_one_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup x
    (withReaders_output_reader T.signature x) o _ hfo
  obtain ⟨t₂, hdec2, hl2⟩ := toListS_tupCoords_one_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup x
    (withReaders_input_reader T.signature x) i _ hfi
  have hwo : ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)).length = 1 := by
    rw [withReaders_output_reader]
    rfl
  have hwi : ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)).length = 1 := by
    rw [withReaders_input_reader]
    rfl
  rw [(lab_twoPath hwo _ _).1, (lab_twoPath hwo _ _).2] at hl1
  rw [(lab_twoPath hwi _ _).1, (lab_twoPath hwi _ _).2] at hl2
  have hτ1 : ∀ j, tupT Φ (someL σ') (sOf ρ) tup x t₁ j = ι' j := fun j => by
    have h := congrArg Prod.fst (hpos j)
    simp only [readerPos] at h
    rwa [hdec1, crdAt_ofFn] at h
  have hτ2 : ∀ j, tupT Φ (someL σ') (sOf ρ) tup x t₂ j = ι j := fun j => by
    have h := congrArg Prod.snd (hpos j)
    simp only [readerPos] at h
    rwa [hdec2, crdAt_ofFn] at h
  have hg1 : grT Φ (someL σ') Fr.gr x t₁ = rt (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l := by
    have h := (hgr ⟨0, hsx⟩).1
    rw [hdec1, getD_ofFn_crd, crdAt_ofFn] at h
    exact (Prod.mk.inj (crd.injective h)).1
  have hg2 : grT Φ (someL σ') Fr.gr x t₂ = rt (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l := by
    have h := (hgr ⟨0, hsx⟩).2
    rw [hdec2, getD_ofFn_crd, crdAt_ofFn] at h
    exact (Prod.mk.inj (crd.injective h)).1
  refine ⟨?_, ?_⟩
  · suffices h : ∀ a b : J₀, (a, b) = coordLabels Φ (someL σ') x t₁ →
        Fr.sp x a b (rt (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l) ι' from h _ _ hl1.symm
    intro a b hab
    obtain ⟨rfl, rfl⟩ : a = (coordLabels Φ (someL σ') x t₁).1 ∧ b = (coordLabels Φ (someL σ') x t₁).2 := by
      rw [← hab]
      exact ⟨rfl, rfl⟩
    rw [hsp]
    exact ⟨((totEquiv Φ (someL σ') x).symm t₁).2, hg1, funext hτ1⟩
  · suffices h : ∀ a b : J₀, (a, b) = coordLabels Φ (someL σ') x t₂ →
        Fr.sp x a b (rt (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l) ι from h _ _ hl2.symm
    intro a b hab
    obtain ⟨rfl, rfl⟩ : a = (coordLabels Φ (someL σ') x t₂).1 ∧ b = (coordLabels Φ (someL σ') x t₂).2 := by
      rw [← hab]
      exact ⟨rfl, rfl⟩
    rw [hsp]
    exact ⟨((totEquiv Φ (someL σ') x).symm t₂).2, hg2, funext hτ2⟩

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
