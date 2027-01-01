module

public import SymPlGH.Even.Direct.CodeLetterMate
public import SymPlGH.Even.Direct.EntrancePacketLetter

/-!
# The code blocks of the table are compressions of placed crossings

Lemma 14.24: the block
`(j, i)` of the passage of a code through a letter is a nonzero field multiple of the compression of
the placed crossing of the code word over the letter word, by the coordinates of the letter and of
the code, read on lists of colours.

* `codeCrossing_numberedCodeEntry`: the numbered entries of a code passage, on words given as
  lists, are `κ` times the compressed table of a placed crossing, `κ ≠ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix

variable {n b q d m : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {K' : Type} [Field K'] [StarRing K'] (ι : P.field.K →+* K')
  {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {chart : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ}
  {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent} {J : Matrix (Fin b → Fin q ⊕ Fin q) D ℂ}

/-- **The code blocks as compressed crossings** (Lemma 14.24): on the physical words `w`
of the letter and `cw` of the code, with current functions `pc` and `cc`, the numbered entries of a
code passage are a nonzero multiple of the compression of a placed crossing by the list
coordinates of the letter and of the code. -/
theorem codeCrossing_numberedCodeEntry (eX : X ≃ Fin d) (eD : D ≃ Fin m)
    (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (Ec : D → (Fin b → Fin q ⊕ Fin q) → K')
    (w : List Bool) (hw : w.length = n) (hu : ∀ k, u k = w.get (Fin.cast hw.symm k))
    (pc : Fin w.length → R.PortCurrent) (hp : ∀ k, p k = pc (Fin.cast hw.symm k))
    (cw : List Bool) (hcw : cw.length = b) (hcu : ∀ k, codeWord k = cw.get (Fin.cast hcw.symm k))
    (cc : Fin cw.length → R.PortCurrent) (hcc : ∀ k, codeCurrent k = cc (Fin.cast hcw.symm k)) :
    ∃ κ : K', κ ≠ 0 ∧
      ∃ G : MarkedRectangularOperator R (Fin.append cw.get w.get) (Fin.append w.get cw.get)
        (Fin.append cc pc) (Fin.append pc cc),
      ∀ j i a c, j < m → i < m → a < d → c < d →
        numberedCodeEntry ι eX eD W E Ec j i a c = κ *
          ∑ y : Fin w.length → Fin q ⊕ Fin q, ∑ y' : Fin cw.length → Fin q ⊕ Fin q,
            ∑ z' : Fin cw.length → Fin q ⊕ Fin q, ∑ z : Fin w.length → Fin q ⊕ Fin q,
              star (listChart eX E a (List.ofFn y)) * star (listChart eD Ec j (List.ofFn y')) *
                ι (G.table (Fin.append y y') (Fin.append z' z)) * listChart eD Ec i (List.ofFn z') *
                  listChart eX E c (List.ofFn z) := by
  subst hw hcw
  obtain rfl : u = w.get := funext fun k => hu k
  obtain rfl : p = pc := funext fun k => hp k
  obtain rfl : codeWord = cw.get := funext fun k => hcu k
  obtain rfl : codeCurrent = cc := funext fun k => hcc k
  refine ⟨(ι W.scale)⁻¹, inv_ne_zero ((map_ne_zero ι).2 W.scale.ne_zero), W.placed, ?_⟩
  intro j i a c hj hi ha hc
  simp only [numberedCodeEntry, ha, hc, hj, hi, and_self, ↓reduceDIte, codeEntry]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z _ => ?_
  rw [listChart_ofFn eX E ha, listChart_ofFn eX E hc, listChart_ofFn eD Ec hj, listChart_ofFn eD Ec hi]

/-- **The code blocks of the dual letter are the mates** (Lemma 14.24): the entries of the
code passage through the genuine dual letter, read in the conjugate reversed coordinates, are the
entries of the passage through the letter with the colours and the coordinates exchanged. -/
theorem numberedCodeEntry_mate {φ : K' →+* ℂ} (starMap : ∀ z, φ (star z) = star (φ z))
    (hι : ∀ z, φ (ι z) = embed z) (eX : X ≃ Fin d) (eD : D ≃ Fin m)
    (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (word : codeWord ∘ Fin.rev = codeWord) (current : (fun i => -codeCurrent i.rev) = codeCurrent)
    (selfDual : reverseDualProbeChart J = J) (chartIso : chartᴴ * chart = 1) (codeIso : Jᴴ * J = 1)
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (read : ∀ a y, φ (E a y) = chart y a)
    (Ec : D → (Fin b → Fin q ⊕ Fin q) → K') (readCode : ∀ k y, φ (Ec k y) = J y k) (j i a c : ℕ) :
    numberedCodeEntry ι eX eD (W.mate word current selfDual) (dualChart E) Ec j i a c =
      numberedCodeEntry ι eX eD W E Ec i j c a := by
  apply φ.injective
  have dualIso : (reverseDualProbeChart chart)ᴴ * reverseDualProbeChart chart = 1 := by
    ext a c
    have e := congrFun (congrFun chartIso a) c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at e ⊢
    have turn : ∑ y, star (reverseDualProbeChart chart y a) * reverseDualProbeChart chart y c =
        star (∑ y, star (chart y a) * chart y c) := by
      rw [star_sum, ← (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin q ⊕ Fin q))).sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have back : (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin q ⊕ Fin q)) y) ∘ Fin.rev = y := by
        funext k
        simp [Equiv.arrowCongr]
      simp only [reverseDualProbeChart, Matrix.of_apply, back, star_mul', star_star]
    rw [turn, e]
    by_cases h : a = c
    · subst h; simp
    · simp [h]
  have dualRead : ∀ a y, φ (dualChart E a y) = reverseDualProbeChart chart y a := by
    intro a y
    rw [dualChart, starMap, read]
    rfl
  rw [map_numberedCodeEntry ι starMap hι eX eD _ dualIso codeIso (dualChart E) dualRead Ec readCode,
    map_numberedCodeEntry ι starMap hι eX eD W chartIso codeIso E read Ec readCode]
  unfold natBlock
  by_cases h : a < d ∧ c < d ∧ j < m ∧ i < m
  · have h' : c < d ∧ a < d ∧ i < m ∧ j < m := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    rfl
  · have h' : ¬ (c < d ∧ a < d ∧ i < m ∧ j < m) := fun h' => h ⟨h'.2.1, h'.1, h'.2.2.2, h'.2.2.1⟩
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
/-- An entry of a function is the entry of its list. -/
theorem list_get_ofFn_word {k : ℕ} (v : Fin k → Bool) (i : Fin k) :
    v i = (List.ofFn v).get (Fin.cast List.length_ofFn.symm i) := by
  simp

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
/-- A current of a family is the current at the cast index of its list. -/
theorem currentAt_ofFn_word {k : ℕ} (c : Fin k → R.PortCurrent) (i : Fin k) :
    c i = currentAt R (List.ofFn c) (Fin.cast (List.length_ofFn (f := c)).symm i) := by
  unfold currentAt
  simp

/-- **The code crossing of an oriented letter** (Lemma 14.24): for both orientations of
a letter (the dual reading the mate), the oriented code blocks are a nonzero multiple of the
compression of a placed crossing of the code word over the oriented letter word, with the current
words of the code and of the oriented letter, in the list coordinates of the code and of the
oriented letter. -/
theorem codeCrossing_oriented {φ : K' →+* ℂ} (starMap : ∀ z, φ (star z) = star (φ z))
    (hι : ∀ z, φ (ι z) = embed z) (eX : X ≃ Fin d) (eD : D ≃ Fin m)
    (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (word : codeWord ∘ Fin.rev = codeWord) (current : (fun i => -codeCurrent i.rev) = codeCurrent)
    (selfDual : reverseDualProbeChart J = J) (chartIso : chartᴴ * chart = 1) (codeIso : Jᴴ * J = 1)
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (read : ∀ a y, φ (E a y) = chart y a)
    (Ec : D → (Fin b → Fin q ⊕ Fin q) → K') (readCode : ∀ k y, φ (Ec k y) = J y k) (o : Bool) :
    ∃ κ : K', κ ≠ 0 ∧
      ∃ G : MarkedRectangularOperator R
        (Fin.append (List.ofFn codeWord).get (orFine (fun _ => List.ofFn u) (0, o)).get)
        (Fin.append (orFine (fun _ => List.ofFn u) (0, o)).get (List.ofFn codeWord).get)
        (Fin.append (currentAt R (List.ofFn codeCurrent)) (currentAt R (orCurrent R (fun _ => List.ofFn p) (0, o))))
        (Fin.append (currentAt R (orCurrent R (fun _ => List.ofFn p) (0, o))) (currentAt R (List.ofFn codeCurrent))),
      ∀ j i a c, j < m → i < m → a < d → c < d →
        orientedPass (numberedCodeEntry ι eX eD W E Ec) o j i a c = κ *
          ∑ y : Fin (orFine (fun _ => List.ofFn u) (0, o)).length → Fin q ⊕ Fin q,
            ∑ y' : Fin (List.ofFn codeWord).length → Fin q ⊕ Fin q,
            ∑ z' : Fin (List.ofFn codeWord).length → Fin q ⊕ Fin q,
            ∑ z : Fin (orFine (fun _ => List.ofFn u) (0, o)).length → Fin q ⊕ Fin q,
              star (orEmbed (fun _ => listChart eX E) (0, o) a (List.ofFn y)) *
                star (listChart eD Ec j (List.ofFn y')) *
                ι (G.table (Fin.append y y') (Fin.append z' z)) * listChart eD Ec i (List.ofFn z') *
                  orEmbed (fun _ => listChart eX E) (0, o) c (List.ofFn z) := by
  cases o
  · obtain ⟨κ, hκ, G, e⟩ := codeCrossing_numberedCodeEntry ι eX eD W E Ec (List.ofFn u) List.length_ofFn
      (list_get_ofFn_word u) (currentAt R (List.ofFn p)) (currentAt_ofFn_word p)
      (List.ofFn codeWord) List.length_ofFn (list_get_ofFn_word codeWord)
      (currentAt R (List.ofFn codeCurrent)) (currentAt_ofFn_word codeCurrent)
    exact ⟨κ, hκ, G, fun j i a c hj hi ha hc => e j i a c hj hi ha hc⟩
  · have hw : (List.ofFn u).reverse.length = n := by simp
    have hu : ∀ k, (u ∘ Fin.rev) k = (List.ofFn u).reverse.get (Fin.cast hw.symm k) := fun k => by
      simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_cast, List.getElem_reverse, List.length_ofFn,
        List.getElem_ofFn]
      congr 1
      ext
      simp only [Fin.val_rev]
      omega
    have hp : ∀ k, (fun i => -p i.rev) k =
        currentAt R (((List.ofFn p).map Neg.neg).reverse) (Fin.cast hw.symm k) := fun k => by
      rw [currentAt_reverse_ofFn (R := R) (Fin.cast hw.symm k) (by simp)]
      simp only
      congr 2
    obtain ⟨κ, hκ, G, e⟩ := codeCrossing_numberedCodeEntry ι eX eD (W.mate word current selfDual) (dualChart E) Ec
      (List.ofFn u).reverse hw hu (currentAt R (((List.ofFn p).map Neg.neg).reverse)) hp
      (List.ofFn codeWord) List.length_ofFn (list_get_ofFn_word codeWord)
      (currentAt R (List.ofFn codeCurrent)) (currentAt_ofFn_word codeCurrent)
    refine ⟨κ, hκ, G, fun j i a c hj hi ha hc => ?_⟩
    show numberedCodeEntry ι eX eD W E Ec i j c a = _
    rw [← numberedCodeEntry_mate ι starMap hι eX eD W word current selfDual chartIso codeIso E read Ec readCode,
      e j i a c hj hi ha hc]
    simp only [listChart_dualChart]
    rfl

end SymPlGH.Record.Direct
