module

public import SymPlGH.Even.Direct.Route.RouteTransportStrip
public import SymPlGH.Evaluation.Odd.Record.Row.RowSlotCodes
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The legs of the reader layer of the bent strip of a transport visit

For Lemma 14.36: the supports are pulled back to the domain through the positions and the lists, by slot images of
group words, which commute with the operation; for Lemma 14.37: the mirror of a selected word (Lemma 14.34), with the
slot legs of a resolved reference edge (Lemma 13.27), read in the labelled frame of Lemma 14.24.

On the slot legs a reader slot is read on one leg valued in the global number of its slot. The code of the position of
a letter of a selected word read from the layer of readers of that word is the code of its selected letter
(`selSlotCode`, `LiftedLetters.posCode_posOfReads`). So the legs of the reader layer of a family of selected words
commute exactly when the codes of their selected letters combine under the operation, position by position
(`SlotsCombine`):

* `LiftedLetters.slotsCombine_iff_posCode`, `LiftedLetters.commutingLegs_readsOn_of_slots`: the two forms;
* `slotsCombine_append`, `slotsCombine_take`, `slotsCombine_reverse`, `slotsCombine_mirSel`: the codes combine along
  the strip selections, the mirror of the travelling part of a selected input followed by a selected output, when they
  combine on the parts: the mirror carries every selected letter to a letter of the same sort at the same slot
  (`selSlotCode_curSel`);
* `routeBent_hreads`: **the legs of the reader layer of the output of the bent strip of a transport visit commute**
  (the field `hreads` of `TransportStripRows`) when the codes of the strip selections combine; `routeBent_hreads_mirSel`
  at strip selections the mirror of the travelling part of a selected input followed by a selected output, the codes of
  both read in the positions of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Letter Word dualLetter readsOn)

/-! ## The codes of selected letters -/

section Codes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (hq : R.slotWidth ≤ q)

/-- **The code of a selected letter**: the global number of its slot. -/
def selSlotCode (x : Σ a : Fin R.letters, Fin (R.readerCount a)) : Fin q :=
  Fin.castLE hq (R.globalSlot ⟨R.letterSort x.1, R.readerSlot x.1 x.2⟩)

/-- The code of the position of a letter of a word is the code of its letter in the selected word of the positions. -/
theorem posCode_eq_selSlotCode {w : List (Fin R.letters)} {pos : (j : Fin w.length) → Fin (R.readerCount (w.get j))}
    {s : SelWord R} (h : selectedAt w pos = s) (j : Fin w.length) (hj : j.val < s.length) :
    posCode hq w pos j = selSlotCode hq (s[j.val]'hj) := by
  subst h
  have e := List.getElem_ofFn
    (f := fun i : Fin w.length => (⟨w.get i, pos i⟩ : Σ a : Fin R.letters, Fin (R.readerCount a))) hj
  unfold posCode selSlotCode
  unfold selectedAt
  rw [e]

/-- **A selected letter carried to a letter of its sort keeps its code.** -/
theorem selSlotCode_curSel [R.PrincipalReaders] (c : Fin R.letters) (x : Σ a : Fin R.letters, Fin (R.readerCount a))
    (h : R.letterSort c = R.letterSort x.1) : selSlotCode hq (curSel c x) = selSlotCode hq x := by
  unfold selSlotCode
  congr 2
  by_cases hx : x.2.val < R.readerCount c
  · have e : curSel c x = ⟨c, ⟨x.2.val, hx⟩⟩ := by simp [curSel, hx]
    rw [e]
    exact Sigma.ext h ((Fin.heq_ext_iff (congrArg R.slots h)).mpr (by simp only [R.readerSlot_val]))
  · have e : curSel c x = x := by simp [curSel, hx]
    rw [e]

variable {N : ℕ} (op : Fin q → Fin q → Fin q → Fin q) (D : (Fin N → Fin q) → Prop)

/-- **The codes of a family of selected words combine under the operation**, position by position, on the domain. -/
def SlotsCombine (s : (Fin N → Fin q) → SelWord R) : Prop :=
  ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ (j : ℕ) (h : j < (s fun x => op (z₁ x) (z₂ x) (z₃ x)).length)
    (h₁ : j < (s z₁).length) (h₂ : j < (s z₂).length) (h₃ : j < (s z₃).length),
    selSlotCode hq ((s fun x => op (z₁ x) (z₂ x) (z₃ x))[j]) =
      op (selSlotCode hq ((s z₁)[j])) (selSlotCode hq ((s z₂)[j])) (selSlotCode hq ((s z₃)[j]))

variable {hq op D}

/-- Slot combination depends only on the slots given. -/
theorem slotsCombine_congr {s s' : (Fin N → Fin q) → SelWord R} (e : ∀ z, s z = s' z)
    (h : SlotsCombine hq op D s) : SlotsCombine hq op D s' := by
  have e' : s = s' := funext e
  subst e'
  exact h

/-- On a domain preserved by the operation the codes of two families equal on the domain combine together. -/
theorem slotsCombine_congr_on (hD : PreservesRelation op D) {s s' : (Fin N → Fin q) → SelWord R}
    (e : ∀ z, D z → s z = s' z) (h : SlotsCombine hq op D s) : SlotsCombine hq op D s' := by
  intro z₁ z₂ z₃ d₁ d₂ d₃ j h₀ h₁ h₂ h₃
  have e₀ := e _ (hD z₁ z₂ z₃ d₁ d₂ d₃)
  rw [List.getElem_of_eq e₀.symm h₀, List.getElem_of_eq (e z₁ d₁).symm h₁, List.getElem_of_eq (e z₂ d₂).symm h₂,
    List.getElem_of_eq (e z₃ d₃).symm h₃]
  exact h z₁ z₂ z₃ d₁ d₂ d₃ j _ _ _ _

/-- Slot combination is preserved by concatenation. -/
theorem slotsCombine_append {a b : (Fin N → Fin q) → SelWord R} {m : ℕ} (ha : ∀ z, (a z).length = m)
    (hca : SlotsCombine hq op D a) (hcb : SlotsCombine hq op D b) : SlotsCombine hq op D fun z => a z ++ b z := by
  intro z₁ z₂ z₃ d₁ d₂ d₃ j h h₁ h₂ h₃
  by_cases hj : j < m
  · have g : ∀ z, j < (a z).length := fun z => (ha z).symm ▸ hj
    simp only [List.getElem_append_left (g _)]
    exact hca z₁ z₂ z₃ d₁ d₂ d₃ j _ _ _ _
  · have g : ∀ z, ¬ j < (a z).length := fun z => (ha z).symm ▸ hj
    simp only [List.length_append, ha] at h h₁ h₂ h₃
    have key : ∀ z (hz : j < (a z ++ b z).length), (a z ++ b z)[j] = (b z)[j - m]'(by
        simp only [List.length_append, ha] at hz; omega) := by
      intro z hz
      rw [List.getElem_append_right (Nat.not_lt.mp (g z))]
      simp only [ha]
    rw [key, key, key, key]
    exact hcb z₁ z₂ z₃ d₁ d₂ d₃ (j - m) _ _ _ _

/-- Slot combination is preserved by taking prefixes. -/
theorem slotsCombine_take {s : (Fin N → Fin q) → SelWord R} (k : ℕ) (hc : SlotsCombine hq op D s) :
    SlotsCombine hq op D fun z => (s z).take k := by
  intro z₁ z₂ z₃ d₁ d₂ d₃ j h h₁ h₂ h₃
  simp only [List.getElem_take]
  simp only [List.length_take] at h h₁ h₂ h₃
  exact hc z₁ z₂ z₃ d₁ d₂ d₃ j (by omega) (by omega) (by omega) (by omega)

/-- Slot combination is preserved by reversal. -/
theorem slotsCombine_reverse {s : (Fin N → Fin q) → SelWord R} {m : ℕ} (hs : ∀ z, (s z).length = m)
    (hc : SlotsCombine hq op D s) : SlotsCombine hq op D fun z => (s z).reverse := by
  intro z₁ z₂ z₃ d₁ d₂ d₃ j h h₁ h₂ h₃
  simp only [List.length_reverse, hs] at h h₁ h₂ h₃
  have g : ∀ z, (s z).reverse[j]'(by simp [hs]; omega) = (s z)[m - 1 - j]'(by rw [hs]; omega) := by
    intro z
    simp [List.getElem_reverse, hs]
  rw [g, g, g, g]
  exact hc z₁ z₂ z₃ d₁ d₂ d₃ (m - 1 - j) _ _ _ _

/-- Slot combination is preserved by zipping with the current selection. -/
theorem slotsCombine_zipWith_curSel [R.PrincipalReaders] (lo : Letter → Fin R.letters)
  (Y : Word) {s : (Fin N → Fin q) → SelWord R}
    (Z : List (Fin R.letters)) (hZ : ∀ z, (s z).letters = Z)
    (hsort : ∀ (j : ℕ) (h₁ : j < Y.length) (h₂ : j < Z.length),
      R.letterSort (lo (dualLetter Y[j])) = R.letterSort Z[j])
    (hc : SlotsCombine hq op D s) :
    SlotsCombine hq op D fun z => List.zipWith (fun y x => curSel (lo (dualLetter y)) x) Y (s z) := by
  have hlen : ∀ z, (s z).length = Z.length := fun z => by rw [← hZ z]; simp
  have hfst : ∀ z (j : ℕ) (hj : j < (s z).length), ((s z)[j]).1 = Z[j]'(hlen z ▸ hj) := by
    intro z j hj
    have e := congrArg (fun w : List (Fin R.letters) => w[j]?) (hZ z)
    simp only [SelWord.letters, List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlen z ▸ hj), Option.map_some, Option.some.injEq] at e
    exact e
  have key : ∀ z (j : ℕ) (hj : j < (List.zipWith (fun y x => curSel (lo (dualLetter y)) x) Y (s z)).length),
      selSlotCode hq ((List.zipWith (fun y x => curSel (lo (dualLetter y)) x) Y (s z))[j]) =
        selSlotCode hq ((s z)[j]'(by simp at hj; omega)) := by
    intro z j hj
    simp only [List.length_zipWith] at hj
    simp only [List.getElem_zipWith]
    exact selSlotCode_curSel hq _ _ ((hsort j (by omega) (by rw [← hlen z]; omega)).trans
      (congrArg R.letterSort (hfst z j (by omega))).symm)
  intro z₁ z₂ z₃ d₁ d₂ d₃ j h h₁ h₂ h₃
  rw [key, key, key, key]
  exact hc z₁ z₂ z₃ d₁ d₂ d₃ j _ _ _ _

/-- **The codes of the mirrors of a family of selected words combine** when theirs do: the mirror carries every
selected letter to the dual of the letter of `Y` at its place, of the same sort, at the same slot. -/
theorem slotsCombine_mirSel [R.PrincipalReaders] (lo : Letter → Fin R.letters)
  (Y : Word) {s : (Fin N → Fin q) → SelWord R}
    (Z : List (Fin R.letters)) (hZ : ∀ z, (s z).letters = Z)
    (hsort : ∀ (j : ℕ) (h₁ : j < Y.reverse.length) (h₂ : j < Z.reverse.length),
      R.letterSort (lo (dualLetter Y.reverse[j])) = R.letterSort Z.reverse[j])
    (hc : SlotsCombine hq op D s) : SlotsCombine hq op D fun z => mirSel lo Y (s z) := by
  have hlen : ∀ z, (s z).length = Z.length := fun z => by rw [← hZ z]; simp
  refine slotsCombine_zipWith_curSel lo Y.reverse Z.reverse (fun z => ?_) hsort (slotsCombine_reverse hlen hc)
  rw [← hZ z]
  simp [SelWord.letters, List.map_reverse]

/-- **The codes of the strip selections combine**: the mirror on `Y` of the first `|Y|` letters of a selected input
followed by a selected output, when the codes of the inputs and of the outputs combine. -/
theorem slotsCombine_mirSel_append [R.PrincipalReaders] (lo : Letter → Fin R.letters)
  (Y : Word) {su sv : (Fin N → Fin q) → SelWord R}
    (Z : List (Fin R.letters)) (hZ : ∀ z, SelWord.letters ((su z).take Y.length) = Z)
    (hsort : ∀ (j : ℕ) (h₁ : j < Y.reverse.length) (h₂ : j < Z.reverse.length),
      R.letterSort (lo (dualLetter Y.reverse[j])) = R.letterSort Z.reverse[j])
    (hcu : SlotsCombine hq op D su) (hcv : SlotsCombine hq op D sv) :
    SlotsCombine hq op D fun z => mirSel lo Y ((su z).take Y.length) ++ sv z := by
  have hlen : ∀ z, (mirSel lo Y ((su z).take Y.length)).length = min Y.length Z.length := by
    intro z
    have e : ((su z).take Y.length).length = Z.length := by rw [← hZ z]; simp
    simp [mirSel, List.length_zipWith, e]
  exact slotsCombine_append hlen (slotsCombine_mirSel lo Y Z hZ hsort (slotsCombine_take Y.length hcu)) hcv

/-- **The codes of the strip selections combine** with the letters of the travelling part of the inputs the letters
of `Y`, every letter of `Y` of the sort of its dual. -/
theorem slotsCombine_mirSel_append_map [R.PrincipalReaders] (lo : Letter → Fin R.letters) (Y : Word)
    {su sv : (Fin N → Fin q) → SelWord R} (hYt : ∀ z, SelWord.letters ((su z).take Y.length) = Y.map lo)
    (hsortY : ∀ y ∈ Y, R.letterSort (lo (dualLetter y)) = R.letterSort (lo y))
    (hcu : SlotsCombine hq op D su) (hcv : SlotsCombine hq op D sv) :
    SlotsCombine hq op D fun z => mirSel lo Y ((su z).take Y.length) ++ sv z := by
  refine slotsCombine_mirSel_append lo Y (Y.map lo) hYt (fun j h₁ h₂ => ?_) hcu hcv
  simp only [List.getElem_reverse, List.getElem_map, List.length_map]
  exact hsortY _ (List.getElem_mem _)

end Codes

/-! ## The legs of the layer of readers of a family of selected words -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {q d : ℕ} (hq : R.slotWidth ≤ q)

/-- **The code of the position of a letter read from the layer of readers of a selected word is the code of its
selected letter.** -/
theorem posCode_posOfReads (u : List (Fin n)) (l : H) (tu : TSel readers) (htu : tu.letters = u)
    (j : Fin (T.word u l).length) (hj : j.val < (T.selWord readers hreaders tu l).length) :
    posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u tu htu)) j =
      selSlotCode hq ((T.selWord readers hreaders tu l)[j.val]'hj) :=
  posCode_eq_selSlotCode hq (T.selectedAt_posOfReads hreaders u l tu htu) j hj

/-- A selected word with the given letters has the length of the lifted word. -/
theorem length_selWord_of_letters (tu : TSel readers) (l : H) {u : List (Fin n)} (htu : tu.letters = u) :
    (T.selWord readers hreaders tu l).length = (T.word u l).length := by
  rw [← List.length_map Sigma.fst]
  exact congrArg List.length (T.letters_selWord readers hreaders tu l htu)

variable {N : ℕ} (op : Fin q → Fin q → Fin q → Fin q) (D : (Fin N → Fin q) → Prop)

/-- **The codes of the positions of a family of selected words combine exactly when the codes of their selected
letters do.** -/
theorem slotsCombine_iff_posCode (u : List (Fin n)) (l : H) (tw : (Fin N → Fin q) → TSel readers)
    (htw : ∀ z, (tw z).letters = u) :
    SlotsCombine hq op D (fun z => T.selWord readers hreaders (tw z) l) ↔
      ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
        posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u
          (tw fun x => op (z₁ x) (z₂ x) (z₃ x)) (htw _))) j =
          op (posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u (tw z₁)
              (htw _))) j)
            (posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u (tw z₂)
              (htw _))) j)
            (posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u (tw z₃)
              (htw _))) j) := by
  have hl : ∀ z, (T.selWord readers hreaders (tw z) l).length = (T.word u l).length :=
    fun z => T.length_selWord_of_letters hreaders (tw z) l (htw z)
  constructor
  · intro hc z₁ z₂ z₃ d₁ d₂ d₃ j
    rw [T.posCode_posOfReads hreaders hq u l _ _ j (by rw [hl]; exact j.2),
      T.posCode_posOfReads hreaders hq u l _ _ j (by rw [hl]; exact j.2),
      T.posCode_posOfReads hreaders hq u l _ _ j (by rw [hl]; exact j.2),
      T.posCode_posOfReads hreaders hq u l _ _ j (by rw [hl]; exact j.2)]
    exact hc z₁ z₂ z₃ d₁ d₂ d₃ j.val _ _ _ _
  · intro hp z₁ z₂ z₃ d₁ d₂ d₃ j h h₁ h₂ h₃
    have hj : j < (T.word u l).length := by rw [← hl z₁]; exact h₁
    have e := hp z₁ z₂ z₃ d₁ d₂ d₃ ⟨j, hj⟩
    rwa [T.posCode_posOfReads hreaders hq u l _ _ ⟨j, hj⟩ h, T.posCode_posOfReads hreaders hq u l _ _ ⟨j, hj⟩ h₁,
      T.posCode_posOfReads hreaders hq u l _ _ ⟨j, hj⟩ h₂, T.posCode_posOfReads hreaders hq u l _ _ ⟨j, hj⟩ h₃] at e

/-- **The legs of the layer of readers of a family of selected words commute on the slot legs** when the codes of
their selected letters combine under the operation (Lemmas 13.27 and 14.36). -/
theorem commutingLegs_readsOn_of_slots [R.PrincipalReaders] (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (A : H → Matrix R.Reg R.Reg L.K) (u : List (Fin n)) (ρ : H) (tw : (Fin N → Fin q) → TSel readers)
    (htw : ∀ z, (tw z).letters = u)
    (hc : SlotsCombine hq op D (fun z => T.selWord readers hreaders (tw z) (leftLift T.σ u ρ))) :
    T.CommutingLegs (RecordCodeLegs.ofSlots R hq laws) code hr mat A op ρ (readsOn (S := S) u) D
      (fun z => Expr.selReadsLabelsOn (S := S) u (tw z) (htw z)) :=
  T.commutingLegs_readsOn_of_posCode hreaders code hr mat A op D hq u ρ _ rfl _
    ((T.slotsCombine_iff_posCode hreaders hq op D u _ tw htw).mp hc)

/-- **The codes of the selected words of a family read through the positions of the walk combine** (the form of the
position producers of the walk: every selected word replaced by the first slots of `u` when its letters are not
`u`). -/
theorem slotsCombine_orFirst (hpos : ∀ a, 0 < readers a) (u : List (Fin n)) (l : H)
    (tu : (Fin N → Fin q) → TSel readers)
    (hp : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u
        (TSel.orFirst hpos u (tu fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos u _))) j =
        op (posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u
              (TSel.orFirst hpos u (tu z₁)) (TSel.letters_orFirst hpos u _))) j)
          (posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u
              (TSel.orFirst hpos u (tu z₂)) (TSel.letters_orFirst hpos u _))) j)
          (posCode hq (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u
              (TSel.orFirst hpos u (tu z₃)) (TSel.letters_orFirst hpos u _))) j)) :
    SlotsCombine hq op D (fun z => T.selWord readers hreaders (TSel.orFirst hpos u (tu z)) l) :=
  (T.slotsCombine_iff_posCode (S := S) hreaders hq op D u l (fun z => TSel.orFirst hpos u (tu z))
    (fun z => TSel.letters_orFirst hpos u (tu z))).mpr hp

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn)

/-! ## The legs of the reader layer of the output of the bent strip -/

section Reads

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (laws : (TD.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (TD.datum f conj) laws q)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d) {N : ℕ}
  (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (un : Fin (TD.datum f conj).letters → Fin (2 * κ.names.length))
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)

include hreaders hunlo in
/-- **The legs of the reader layer of the output of the bent strip of a transport visit commute** (the field `hreads`
of `TransportStripRows`; Lemmas 13.27 and 14.36): on the slot legs, when the codes of the strip selections combine
under the operation on the domain. -/
theorem routeBent_hreads {hq : (TD.datum f conj).slotWidth ≤ q} (hCL : CL = RecordCodeLegs.ofSlots _ hq laws)
    (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V)
    {uS vS : List (Fin (TD.datum f conj).letters)} {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (sel : (Fin N → Fin q) → SelWord (TD.datum f conj)) (hsel : ∀ z, (sel z).letters = vS)
    (hc : SlotsCombine hq op D sel) :
    (routeLifted TD f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op l
      (readsOn (S := routeSignatureM C₀ f conj)
        (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
          Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)])) D
      (fun z => selReadsLabelsOn _ (untypeSel readers un hun (sel z))
        (letters_untypeSel_routeBent TD H s f conj hcs hct mate I readers un hun hunlo Y₀ hN₀ l hkey (sel z)
          (hsel z))) := by
  subst hCL
  have hv : vS = (routeLifted TD f conj s).word
      (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
        Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)])
      (leftLift (routeLifted TD f conj s).σ
        (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
          Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)]) l) :=
    congrArg (fun p : Σ u v, OExpr (TD.datum f conj).signature u v => p.2.1) hkey
  exact (routeLifted TD f conj s).commutingLegs_readsOn_of_slots hreaders hq op D code hr (routeMatM C₀ f conj) A _ l
    (fun z => untypeSel readers un hun (sel z))
    (fun z => letters_untypeSel_routeBent TD H s f conj hcs hct mate I readers un hun hunlo Y₀ hN₀ l hkey (sel z)
      (hsel z))
    (slotsCombine_congr (fun z => (selWord_untypeSel (routeLifted TD f conj s) readers hreaders un hun hunlo (sel z)
      _ _ ((hsel z).trans hv)).symm) hc)

include hreaders hunlo in
/-- **The legs of the reader layer of the output of the bent strip commute at the strip selections** (the field
`hreads` of `TransportStripRows`): the strip selection at `z` in the domain, preserved by the operation, the mirror on
`Y` of the first `|Y|` letters of a selected input `su z` followed by a selected output `sv z`, the codes of both
combining (in the positions of the walk: `LiftedLetters.slotsCombine_orFirst`), the first `|Y|` letters of the inputs
the letters of `Y`, every letter of `Y` of the sort of its dual. -/
theorem routeBent_hreads_mirSel {hq : (TD.datum f conj).slotWidth ≤ q} (hCL : CL = RecordCodeLegs.ofSlots _ hq laws)
    (hD : PreservesRelation op D) (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V)
    {uS vS : List (Fin (TD.datum f conj).letters)} {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (sel : (Fin N → Fin q) → SelWord (TD.datum f conj)) (hsel : ∀ z, (sel z).letters = vS)
    (lo' : Letter → Fin (TD.datum f conj).letters) (Y : Word) (su sv : (Fin N → Fin q) → SelWord (TD.datum f conj))
    (hYt : ∀ z, SelWord.letters ((su z).take Y.length) = Y.map lo')
    (hsortY : ∀ y ∈ Y, (TD.datum f conj).letterSort (lo' (dualLetter y)) = (TD.datum f conj).letterSort (lo' y))
    (hcu : SlotsCombine hq op D su) (hcv : SlotsCombine hq op D sv)
    (hsv : ∀ z, D z → sel z = mirSel lo' Y ((su z).take Y.length) ++ sv z) :
    (routeLifted TD f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op l
      (readsOn (S := routeSignatureM C₀ f conj)
        (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
          Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)])) D
      (fun z => selReadsLabelsOn _ (untypeSel readers un hun (sel z))
        (letters_untypeSel_routeBent TD H s f conj hcs hct mate I readers un hun hunlo Y₀ hN₀ l hkey (sel z)
          (hsel z))) :=
  routeBent_hreads TD H s f conj hcs hct mate I laws CL A readers hreaders code hr D op un hun hunlo hCL Y₀ hN₀ l hkey
    sel hsel (slotsCombine_congr_on hD (fun z hz => (hsv z hz).symm)
      (slotsCombine_mirSel_append_map lo' Y hYt hsortY hcu hcv))

end Reads

end SymPlGH.Record.Direct
