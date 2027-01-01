module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexTraceTags
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexFaceTokens

/-!
# The places of a face after the clearing (Theorem 14.10, Lemma 14.23)

The tags of a list of atoms are cut along its parts (`tagsOf_append`), one tag for each letter of its atoms
(`length_tagsOf`). For tokens with atoms, the letters read at the tokens and the tags of their atoms stand place by
place at the same token and the same letter of it (`tokens_place`), and inside a token at the same atom
(`chunk_place`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (ws : WordProgram)

/-- The number of second halves of cups among a list of atoms. -/
def cupBCount : List CAtom → ℕ
  | [] => 0
  | .cupB _ :: A => cupBCount A + 1
  | _ :: A => cupBCount A

theorem oldFlen_cons_old (it : RItem) (inv : Bool) (A : List CAtom) :
    oldFlen Cat ws (.old it inv :: A) = (CAtom.old it inv).flen Cat ws + oldFlen Cat ws A := by
  simp [oldFlen, cleanA, List.filter_cons, CAtom.kept, atomsWord, Cat.flatW_append, CAtom.flen]

theorem oldFlen_cons_other {a : CAtom} (ha : a.kept = false) (A : List CAtom) :
    oldFlen Cat ws (a :: A) = oldFlen Cat ws A := by
  simp [oldFlen, cleanA, ha]

theorem oldFlen_append (A B : List CAtom) : oldFlen Cat ws (A ++ B) = oldFlen Cat ws A + oldFlen Cat ws B := by
  simp [oldFlen, cleanA_append, atomsWord, Cat.flatW_append]

theorem cupBCount_append : ∀ A B : List CAtom, cupBCount (A ++ B) = cupBCount A + cupBCount B
  | [], B => by simp [cupBCount]
  | a :: A, B => by
    cases a <;> simp [cupBCount, cupBCount_append A B, Nat.add_right_comm]

/-- **The tags of two lists of atoms one after the other.** -/
theorem tagsOf_append : ∀ (A B : List CAtom) (j k : ℕ), (∀ a ∈ A, a.isCorner = false) →
    tagsOf Cat ws (A ++ B) j k = tagsOf Cat ws A j k ++ tagsOf Cat ws B (j + oldFlen Cat ws A) (k + cupBCount A)
  | [], B, j, k, _ => by simp [tagsOf, oldFlen, cleanA, atomsWord, PlusCatalogue.flatW, cupBCount]
  | a :: A, B, j, k, h => by
    have ih := tagsOf_append A B
    cases a with
    | old it inv =>
      simp only [List.cons_append, tagsOf, ih _ _ (fun b hb => h b (List.mem_cons_of_mem _ hb)), oldFlen_cons_old,
        cupBCount, List.append_assoc, Nat.add_assoc]
    | cupA P =>
      simp only [List.cons_append, tagsOf, ih _ _ (fun b hb => h b (List.mem_cons_of_mem _ hb)),
        oldFlen_cons_other Cat ws (show (CAtom.cupA P).kept = false from rfl), cupBCount, List.append_assoc]
    | cupB P =>
      simp only [List.cons_append, tagsOf, ih _ _ (fun b hb => h b (List.mem_cons_of_mem _ hb)),
        oldFlen_cons_other Cat ws (show (CAtom.cupB P).kept = false from rfl), cupBCount, List.append_assoc]
      rw [show k + 1 + cupBCount A = k + (cupBCount A + 1) by omega]
    | gapM g =>
      simp only [List.cons_append, tagsOf, ih _ _ (fun b hb => h b (List.mem_cons_of_mem _ hb)),
        oldFlen_cons_other Cat ws (show (CAtom.gapM g).kept = false from rfl), cupBCount]
    | corner c => exact absurd (h _ List.mem_cons_self) (by simp [CAtom.isCorner])

/-- **One tag for each letter of the atoms.** -/
theorem length_tagsOf : ∀ (A : List CAtom) (j k : ℕ), (∀ a ∈ A, a.isCorner = false) →
    (tagsOf Cat ws A j k).length = (Cat.flatW (atomsWord ws A)).length
  | [], _, _, _ => by simp [tagsOf, atomsWord, PlusCatalogue.flatW]
  | a :: A, j, k, h => by
    have ih := length_tagsOf A
    have hA : ∀ b ∈ A, b.isCorner = false := fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases a with
    | old it inv =>
      simp [tagsOf, ih _ _ hA, atomsWord, Cat.flatW_append, CAtom.flen]
    | cupA P => simp [tagsOf, ih _ _ hA, atomsWord, Cat.flatW_append, CAtom.word]
    | cupB P => simp [tagsOf, ih _ _ hA, atomsWord, Cat.flatW_append, CAtom.word, flatW_dualWord_length]
    | gapM g => simp [tagsOf, ih _ _ hA, atomsWord, CAtom.word, PlusCatalogue.flatW]
    | corner c => exact absurd (h _ List.mem_cons_self) (by simp [CAtom.isCorner])

/-- **A place of a list spelled by parts** lies in one part, at one of its places. -/
theorem flatMap_place {α β : Type} (g : α → List β) : ∀ (X : List α) (p : ℕ), p < (X.flatMap g).length →
    ∃ pre x post o, X = pre ++ x :: post ∧ o < (g x).length ∧ p = (pre.flatMap g).length + o
  | [], p, hp => by simp at hp
  | x :: X, p, hp => by
    by_cases h : p < (g x).length
    · exact ⟨[], x, X, p, rfl, h, by simp⟩
    · rw [List.flatMap_cons, List.length_append] at hp
      obtain ⟨pre, y, post, o, e, ho, hpo⟩ := flatMap_place g X (p - (g x).length) (by omega)
      exact ⟨x :: pre, y, post, o, by simp [e], ho, by rw [List.flatMap_cons, List.length_append]; omega⟩

/-- The atoms of a list of tokens, without their stacks. -/
def tokAtoms (T : List (CTok × List PAtom)) : List CAtom := T.flatMap fun tk => tk.2.map PAtom.erase

theorem tokAtoms_append (A B : List (CTok × List PAtom)) : tokAtoms (A ++ B) = tokAtoms A ++ tokAtoms B := by
  simp [tokAtoms]

theorem tokAtoms_cons (tk : CTok × List PAtom) (B : List (CTok × List PAtom)) :
    tokAtoms (tk :: B) = tk.2.map PAtom.erase ++ tokAtoms B := by
  simp [tokAtoms]

/-- **A token of a face**: not a corner, a gap spelling its gap, an item spelling letters. -/
def FaceTokOK (tk : CTok × List PAtom) : Prop :=
  tk.1.isCornerB = false ∧ (∀ g, tk.1 = .gap g → tk.2 = [.gapM g]) ∧
    ∀ it, tk.1 = .item it → ∀ a ∈ tk.2, a.erase.IsLetter

theorem FaceTokOK.noCorner {tk : CTok × List PAtom} (h : FaceTokOK tk) : ∀ a ∈ tk.2.map PAtom.erase, a.isCorner = false := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨t, C⟩ := tk
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  cases t with
  | gap g => rw [h₂ g rfl] at hb; simp at hb; subst hb; rfl
  | corner c => simp [CTok.isCornerB] at h₁
  | item it => have := h₃ it rfl b hb; cases b <;> simp_all [PAtom.erase, CAtom.IsLetter, CAtom.isCorner]

theorem FaceTokOK.len {tk : CTok × List PAtom} (h : FaceTokOK tk) :
    (tokSlots Cat ws tk).length = (Cat.flatW (atomsWord ws (tk.2.map PAtom.erase))).length := by
  obtain ⟨h₁, h₂, -⟩ := h
  obtain ⟨t, C⟩ := tk
  cases t with
  | gap g => rw [h₂ g rfl]; simp [tokSlots, atomsWord, PAtom.erase, CAtom.word, PlusCatalogue.flatW]
  | corner c => simp [CTok.isCornerB] at h₁
  | item it => simp [tokSlots, patomsFlen, patomsWord]

theorem tokAtoms_noCorner : ∀ T : List (CTok × List PAtom), (∀ tk ∈ T, FaceTokOK tk) →
    ∀ a ∈ tokAtoms T, a.isCorner = false := by
  intro T hT a ha
  obtain ⟨tk, htk, ha⟩ := List.mem_flatMap.mp ha
  exact (hT tk htk).noCorner a ha

theorem length_tokSlots_flatMap : ∀ T : List (CTok × List PAtom), (∀ tk ∈ T, FaceTokOK tk) → ∀ j k,
    (T.flatMap (tokSlots Cat ws)).length = (tagsOf Cat ws (tokAtoms T) j k).length := by
  intro T hT j k
  rw [length_tagsOf Cat ws _ j k (tokAtoms_noCorner T hT)]
  induction T with
  | nil => simp [tokAtoms, atomsWord, PlusCatalogue.flatW]
  | cons tk T ih =>
    rw [List.flatMap_cons, List.length_append, ih fun t ht => hT t (List.mem_cons_of_mem _ ht), tokAtoms_cons,
      atomsWord_append, Cat.flatW_append, List.length_append, (hT tk List.mem_cons_self).len]

/-- **A place of the letters read at tokens** is a letter of an item token, where the tags of their atoms stand at
the tags of that token. -/
theorem tokens_place (T : List (CTok × List PAtom)) (hT : ∀ tk ∈ T, FaceTokOK tk) (j k p : ℕ)
    (hp : p < (T.flatMap (tokSlots Cat ws)).length) :
    ∃ pre tk post it o, T = pre ++ tk :: post ∧ tk.1 = .item it ∧ o < patomsFlen Cat ws tk.2 ∧
      p = (pre.flatMap (tokSlots Cat ws)).length + o ∧
      (T.flatMap (tokSlots Cat ws))[p]? = some (it.key, it.sideCode, o) ∧
      (tagsOf Cat ws (tokAtoms T) j k)[p]? =
        (tagsOf Cat ws (tk.2.map PAtom.erase) (j + oldFlen Cat ws (tokAtoms pre))
          (k + cupBCount (tokAtoms pre)))[o]? := by
  obtain ⟨pre, tk, post, o, e, ho, hpo⟩ := flatMap_place (tokSlots Cat ws) T p hp
  have hpre : ∀ t ∈ pre, FaceTokOK t := fun t ht => hT t (by rw [e]; exact List.mem_append_left _ ht)
  have htk : FaceTokOK tk := hT tk (by rw [e]; simp)
  have hpost : ∀ t ∈ post, FaceTokOK t := fun t ht => hT t (by rw [e]; simp [ht])
  obtain ⟨t, C⟩ := tk
  cases t with
  | gap g => simp [tokSlots] at ho
  | corner c => simp [FaceTokOK, CTok.isCornerB] at htk
  | item it =>
    have ho' : o < patomsFlen Cat ws C := by simpa [tokSlots] using ho
    refine ⟨pre, (CTok.item it, C), post, it, o, e, rfl, ho', hpo, ?_, ?_⟩
    · rw [e, List.flatMap_append, List.flatMap_cons, hpo, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_append_left ho]
      simp [tokSlots, ho']
    · rw [e, tokAtoms_append, tokAtoms_cons,
        tagsOf_append Cat ws _ _ j k (tokAtoms_noCorner pre hpre),
        tagsOf_append Cat ws _ _ _ _ htk.noCorner, hpo,
        length_tokSlots_flatMap Cat ws pre hpre j k, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_append_left]
      rw [length_tagsOf Cat ws _ _ _ htk.noCorner, ← htk.len]; exact ho

/-- **A letter of a chunk of atoms** is a letter of one atom, where the tags and the old letters stand. -/
theorem chunk_place : ∀ (C : List PAtom), (∀ a ∈ C, a.erase.IsLetter) → ∀ (j k o : ℕ), o < patomsFlen Cat ws C →
    ∃ Cp a Cs o', C = Cp ++ a :: Cs ∧ o' < a.flen Cat ws ∧ o = patomsFlen Cat ws Cp + o' ∧
      (tagsOf Cat ws (C.map PAtom.erase) j k)[o]? =
        (tagsOf Cat ws [a.erase] (j + oldFlen Cat ws (Cp.map PAtom.erase))
          (k + cupBCount (Cp.map PAtom.erase)))[o']? ∧
      backL Cat ws C o = a.back Cat ws o'
  | [], _, _, _, o, ho => by simp [patomsFlen, patomsWord, atomsWord, PlusCatalogue.flatW] at ho
  | a :: C, hl, j, k, o, ho => by
    have hla := hl a List.mem_cons_self
    have hnc : ∀ b ∈ [a.erase], b.isCorner = false := by
      intro b hb; simp at hb; subst hb; cases a <;> simp_all [PAtom.erase, CAtom.IsLetter, CAtom.isCorner]
    have e₁ : (a :: C).map PAtom.erase = [a.erase] ++ C.map PAtom.erase := rfl
    have hlen : (tagsOf Cat ws [a.erase] j k).length = a.flen Cat ws := by
      rw [length_tagsOf Cat ws _ _ _ hnc]; simp [atomsWord, PAtom.flen, CAtom.flen]
    by_cases h : o < a.flen Cat ws
    · refine ⟨[], a, C, o, rfl, h, by simp [patomsFlen_nil], ?_, ?_⟩
      · rw [e₁, tagsOf_append Cat ws _ _ _ _ hnc, List.getElem?_append_left (by rw [hlen]; exact h)]
        simp [oldFlen, cleanA, atomsWord, PlusCatalogue.flatW, cupBCount]
      · simp [backL, h]
    · have ho' : o - a.flen Cat ws < patomsFlen Cat ws C := by
        rw [patomsFlen_cons] at ho; omega
      obtain ⟨Cp, b, Cs, o', e, hb, hoo, ht, hbk⟩ :=
        chunk_place C (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (j + oldFlen Cat ws [a.erase])
          (k + cupBCount [a.erase]) (o - a.flen Cat ws) ho'
      refine ⟨a :: Cp, b, Cs, o', by simp [e], hb, by rw [patomsFlen_cons]; omega, ?_, ?_⟩
      · rw [e₁, tagsOf_append Cat ws _ _ _ _ hnc, List.getElem?_append_right (by rw [hlen]; omega), hlen, ht]
        congr 2
        · rw [show (a :: Cp).map PAtom.erase = [a.erase] ++ Cp.map PAtom.erase from rfl, oldFlen_append]; omega
        · rw [show (a :: Cp).map PAtom.erase = [a.erase] ++ Cp.map PAtom.erase from rfl, cupBCount_append]; omega
      · simp [backL, h, hbk]

end SymPlGH.Paper.Section14Record
