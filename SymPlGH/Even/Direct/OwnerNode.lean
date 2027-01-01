module

public import SymPlGH.Even.Direct.OwnerJunction

/-!
# The live owners

See Section 12. An owner is live with its reads (`live_ownerNode`) when its compiled
recipe reads no input, is typed by letters, has the letters of its row at its output and tables satisfying their links,
when the carried variables of its occurrences are distinct readers of the letters of their decorated letters, and when
its strands link every leaving letter to an entering letter or a start whose oracle value is its start, and every
carried variable of its occurrences to an output letter or such a start. The reads pass the letters of the ports and add
only read variables linked to the letters they read (OwnerReads), so the owner with its reads satisfies
`liveOK_of_conn`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The carried variables of an occurrence -/

section Occurrences

variable (P : DecoProgram) (D : DecoReading R)

/-- **A reader layer on a segment list carries the decorated letters of the list in order**: the entry at place `j`
refers to a decorated letter whose datum letter is the `j`-th letter of the decorated word of the list. -/
theorem carriedAt_refs (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (hl : l.length = ms.length) :
    ∀ e ∈ carriedAt P base l ms, ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      ((segDecoWord P l).map fun t => D.lo t.1)[e.2.2 - base]? = some (D.lo t'.1) := by
  intro e he
  rw [carriedAt, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  have hlen := length_letterRefs P D l ms (fun _ => 1)
  have hj' : j < (DecoSel.den P D ((segSel l ms).map fun _ => (1 : R.Perms))).length := by rw [← hlen]; exact hj
  have hsel := congrArg (fun L => L[j]?) (letterRefs_sel P D l ms (fun _ => 1))
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.map_some,
    refSel] at hsel
  have hlet := congrArg (fun L => L[j]?) (letters_den_segSel P D l ms (fun _ => 1) hl)
  simp only [SelWord.letters, List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some] at hlet
  cases hdw : (decoWordAt P (letterRefs P l ms)[j].2.1 (letterRefs P l ms)[j].2.2.2)[(letterRefs P l ms)[j].2.2.1]? with
  | none => rw [hdw] at hsel; simp at hsel
  | some t' =>
      rw [hdw] at hsel
      have hS := Option.some.inj (Option.some.inj hsel)
      refine ⟨t', rfl, ?_⟩
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_map, ← hlet, ← hS]
      rfl

/-- The variables of the carried entries are distinct. -/
theorem carriedAt_nodup (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) :
    ((carriedAt P base l ms).map fun e => e.2.2).Nodup := by
  have h : (carriedAt P base l ms).map (fun e => e.2.2) =
      (List.range (letterRefs P l ms).length).map (base + ·) := by
    apply List.ext_getElem
    · simp [carriedAt]
    · intro i h1 h2
      simp [carriedAt]
  rw [h]
  exact List.nodup_range.map fun a b hab => by simpa using hab

end Occurrences

/-- **The members of the runs of an owner have one member per segment** of its ports, when its recipe is typed by
segments from the empty word to the segments of its ports and its creators have one member per segment. -/
theorem forall₂_ownerMembers (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
    (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
    (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
    (P : DecoProgram)
    (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop) (addr : ℕ → ℕ)
    (rd : ℕ × Bool → List Bool) (recipe : SymPlGH.Record.Direct.Expr) (row : List (ℕ × Bool))
    (hW : WordsOK NT ws ra cutsAt segs P X carries recipe)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK recipe 0 0 [])
    (hsrc : recipe.segSrc segs ra = [])
    (htgt : (recipe.segTgt segs ra).map segKey = (row.flatMap (portSegsAt segs addr)).map segKey) :
    List.Forall₂ (fun q m => m.length = (portSegsAt segs addr q).length) row
      (ownerMembers NT ws ra cutsAt segs cw cv addr rd recipe row) := by
  have hl0 : ([] : List AccTerm).length = (recipe.segSrc segs ra).length := by rw [hsrc]; rfl
  have hmemLen : (memOut NT ws ra cutsAt segs cw cv recipe 0 0 []).length =
      (row.flatMap (portSegsAt segs addr)).length := by
    rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK recipe 0 0 [] hW hA hl0,
      length_eq_of_key htgt]
  exact forall₂_enterFrames (portSegsAt segs addr) rd 0 row _
    (forall₂_splitRuns (portSegsAt segs addr) row _ hmemLen)

section Node

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool) (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

end Node

end SymPlGH.Record.Direct
