module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.StrandData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledTemplatePhysical

/-!
# The strand data of the compiled roles

The coupons of the tables are the coupons of the roles (`roleOf`, with `ρ.coupon (roleOf c) = c`). On
transition coordinates an odd letter has four strands and every other letter two (`sOf`). The program
of a coupon is the program of its role (`couponLS`), the program of a reader of the letter `a` is one
tabled letter per strand (`readerLS`). Then the coupon and reader programs have the widths of their
words at every configuration (`couponShape_strands`, `readerShape_strands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {D : ℕ}
  [NeZero D] (trs : SlotKey N → Config D → G × G × G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K)

open Classical in
/-- **The number of strands of a letter**: four for an odd letter, two otherwise. -/
def sOf (a : Fin T.letters) : ℕ := if ∃ o, ρ.letter (.odd o) = a then 4 else 2

/-- The number of strands of the letter of a compiled letter `l` is `ksOf l`. -/
theorem sOf_letter (l : CompiledLetter N) : sOf ρ (ρ.letter l) = ksOf l := by
  unfold sOf
  cases l with
  | odd o => simp [ksOf]
  | even =>
    have h : ¬ ∃ o, ρ.letter (.odd o) = ρ.letter .even := by
      rintro ⟨o, h⟩; cases ρ.letter_injective h
    simp only [h, ↓reduceIte]; rfl
  | line r d =>
    have h : ¬ ∃ o, ρ.letter (.odd o) = ρ.letter (.line r d) := by
      rintro ⟨o, h⟩; cases ρ.letter_injective h
    simp only [h, ↓reduceIte]; rfl

/-- The strand length of a word of compiled letters. -/
theorem strandLen_letters (l : List (CompiledLetter N)) : strandLen (sOf ρ) (l.map ρ.letter) = (l.map ksOf).sum := by
  simp only [strandLen, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => sOf_letter ρ x

/-- The program of a coupon: the program of its role. -/
def couponLS (c : Fin T.signature.coupons) :
    List (LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) D)
      (slotCount N T.letters T.signature.coupons)) :=
  roleProg ρ.words (fun w => ρ.coupon (.block w)) (roleOf c)

/-- The program of a reader of the letter `a`: one tabled letter per strand. -/
def readerLS (a : Fin T.letters) :
    List (LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) D)
      (slotCount N T.letters T.signature.coupons)) :=
  readerProg (((List.finRange 4).take (sOf ρ a)).map fun j => kindOf (Slot.reader a j))

variable (hcov : ∀ c, ρ.coupon (roleOf c) = c)

/-- **The reader programs act on the strands of their letter.** -/
theorem readerShape_strands :
    ReaderShape (sOf ρ) (readerLS ρ (D := D)) (strandTab crd trs fr frR frSh plainM)
      (strandTabOf crd trs fr frR frSh plainM) :=
  readerShape_of_length _ _ _ _ fun a => by
    simp only [List.length_map, List.length_take, List.length_finRange]
    omega

/-! ## Consistency of every atom -/

/-- Every letter has at least one strand. -/
theorem sOf_pos (a : Fin T.letters) : 0 < sOf ρ a := by
  unfold sOf; split_ifs <;> omega

/-- Every letter has at most four strands. -/
theorem sOf_le (a : Fin T.letters) : sOf ρ a ≤ 4 := by
  unfold sOf; split_ifs <;> omega

/-- The reader program at a configuration is one reader letter per strand. -/
theorem readerLS_moves (a : Fin T.letters) (τ : Config D) :
    (readerLS ρ (D := D) a).map (fun e => (localMove (strandTab crd trs fr frR frSh plainM)
      (strandTabOf crd trs fr frR frSh plainM) τ e).1) =
      (List.range (sOf ρ a)).map fun j => Move.mat j (readerL crd fun h =>
        frR (.reader a ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h) := by
  rw [readerLS, readerProg_moves]
  apply List.ext_getElem (by simp [Nat.min_eq_left (sOf_le ρ a)])
  intro j h1 h2
  have hj : j < sOf ρ a := by simpa using h2
  have hj4 : j < 4 := lt_of_lt_of_le hj (sOf_le ρ a)
  simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_range]
  rw [strandTab_kind]
  simp only [tabLetter, Slot.Plain, Slot.IsReader, ↓reduceIte]
  have e : ∀ (h : j < (List.finRange 4).length), Fin.cast (List.length_finRange) ⟨j, h⟩ =
      (⟨j % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) := fun h => Fin.ext (Nat.mod_eq_of_lt hj4).symm
  rw [e]

/-! ## Homogeneity -/

/-- A property of all entries of the role programs. -/
theorem roleProg_forall {W' : Type} (words : W' → List (LineLetter N)) (blockC : W' → Fin T.signature.coupons)
    (P : LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) D)
      (slotCount N T.letters T.signature.coupons) → Prop)
    (hs : ∀ kind pos (sl : Slot N T.letters T.signature.coupons), P (slotE kind pos sl)) (hc : ∀ pos, P (crossE pos))
    (k : CompiledRole N W') : ∀ e ∈ roleProg (L := T.letters) (D := D) words blockC k, P e := by
  cases k with
  | block w =>
    intro e he
    simp only [roleProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
    rcases he with (rfl | rfl) | ⟨ℓ, -, rfl⟩ <;> apply hs
  | _ =>
    intro e he
    simp only [roleProg, List.mem_cons, List.not_mem_nil, or_false] at he
    (repeat' (rcases he with rfl | he)) <;> first | apply hs | apply hc

variable (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfr : ∀ sl v v₁ v₂, HomogMat parI (fr sl v v₁ v₂) (frSh sl (v, v₁, v₂)))
  (hfrR : ∀ sl (τ : Config D) h, HomogMat parI (frR sl τ.1 h) (frSh sl τ))
  (hplainH : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config D), sl.Plain → HomogMat par (plainM sl) (frSh sl
      τ))

include hpar hfr hfrR hplainH in
/-- The slot entries are homogeneous moves. -/
theorem homog_slotE (kind : Fin 4) (pos : ℕ) (sl : Slot N T.letters T.signature.coupons) (τ : Config D) :
    MoveHomog par (localMove (strandTab crd trs fr frR frSh plainM) (strandTabOf crd trs fr frR frSh
        plainM) τ
      (slotE kind pos sl)) := by
  have hL : HomogMat par (strandTab crd trs fr frR frSh plainM (strandTabOf crd trs fr frR frSh plainM
      (kindOf sl) τ).1)
      (strandTabOf crd trs fr frR frSh plainM (kindOf sl) τ).2 := by
    rw [strandTab_kind]
    have e2 : (strandTabOf crd trs fr frR frSh plainM (kindOf sl) τ).2 = frSh sl τ := by
      simp [strandTabOf, tabOf, slotTab, kindOf, tabLetter]
    rw [e2]
    unfold tabLetter
    split_ifs with hp hr
    · exact hplainH sl τ hp
    · exact homogMat_readerL crd par parI hpar _ _ fun h => hfrR sl τ h
    · exact homogMat_slotLetter crd par parI hpar sl _ _ _ _ _ (hfr sl τ.1 τ.2.1 τ.2.2)
  simp only [slotE, localMove, tabEntry, instLocal, ↓reduceIte, codeMove, MoveCode.decode]
  split_ifs <;> first | exact hL | trivial

/-- The crossing entries are homogeneous moves. -/
theorem homog_crossE (pos : ℕ) (τ : Config D) :
    MoveHomog par (localMove (strandTab crd trs fr frR frSh plainM) (strandTabOf crd trs fr frR frSh
        plainM) τ
      (crossE (N := N) (L := T.letters) (C := T.signature.coupons) (D := D) pos)) := by
  simp [crossE, localMove, plainEntry, instLocal, codeMove, MoveCode.decode, SMove.toMove, MoveHomog]

include hpar hfr hfrR hplainH in
/-- **The reader programs are homogeneous** at every configuration. -/
theorem readerLS_homog (a : Fin T.letters) :
    ∀ e ∈ readerLS ρ (D := D) a, ∀ τ, MoveHomog par (localMove (strandTab crd trs fr frR frSh plainM)
      (strandTabOf crd trs fr frR frSh plainM) τ e) := by
  intro e he τ
  simp only [readerLS, readerProg, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  have hj' : j < ((List.finRange 4).take (sOf ρ a)).length := by simpa using hj
  have e :
      (((List.finRange 4).take (sOf ρ a)).map fun i =>
          kindOf (Slot.reader (C := T.signature.coupons) (N := N) a i))[j] =
      kindOf (Slot.reader a ((List.finRange 4).take (sOf ρ a))[j]) := List.getElem_map _
  rw [e]
  exact homog_slotE crd trs fr frR frSh plainM par parI hpar hfr hfrR hplainH 1 j (Slot.reader a _) τ

/-! ## The plain roles and the root are nonzero (item (a)) -/

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  (hRootNZ : plainM .rootU ≠ 0)
  (hSwapInv : ∀ ℓ ℓ', ∃ B, B * plainM (.swap ℓ ℓ') = 1) (hBlockInv : ∀ c j, ∃ B, B * plainM (.blockA c j) = 1)
  (hLineNZ : ∀ ℓ, plainM (.lineCup ℓ) ≠ 0)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
