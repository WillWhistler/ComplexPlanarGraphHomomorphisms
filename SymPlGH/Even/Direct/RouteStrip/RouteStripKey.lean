module

public import SymPlGH.Even.Direct.Typed.TypedWordTabs
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShapes

/-!
# The keys of the word tables at the word subdivisions of the cores

See Lemma 14.36 (the word tables of the nodes, read at the keys of the typed tables, and the support of a word
subdivision at a column, read through the word of its right outer identity), at the typed datum of Lemma 13.25 with
the keys of Lemma 14.37.

At a word subdivision of a core visited at the right lift `ρ`, the right outer identity is reached through the second
arm of the composite and the second arms of the two tensor products, at the lift `ρ` with the label and the twist
`1`. Its word `(j, b)` (`stripRightWord`) is read at the typed copy of the node `j` at the lift `l₀` of the copy
(`stripLift`), from which the right lift `ρ` is forced (`stripLift_spec`). The key of the word table of a node
`(j, b)` (`stripNodeKey`) is the typed address of that copy, the orientation `b`, the right lift `ρ` and the member `1`;
that of a word subdivision (`stripKey`) is the key of its right outer word:

* the key passes the condition of the typed tables exactly when the column is reached at `ρ`, the lift `l₀` types the
  node `j` and the letters of `j` are lines (`stripNodeKey_tabOk`, `stripKey_tabOk`), the member `1` lying in every
  subgroup;
* the address is a node of the typed program when `j` is a node of the program (`stripNodeKey_lt`, `stripKey_lt`), and
  `j` is the word of an identity of the expression (`portRefs`, `stripRightWord_mem_portRefs`);
* the word table at the key is the class of the image of the column at the left lift of the node, when the selected
  word of the copy carries the column as the column map of the subdivision does (`stripKey_wordTab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The words of the identities of an expression -/

section Refs

end Refs

section Key

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram) {φ : H →* MulAut RT.Perms} (Γ : Subgroup (RT.Perms ⋊[φ] H))
  {M : MoritaLines RT laws} (reached : H → Fin M.blocks → Prop)

/-- **The lift of the typed copy of a node read at a right lift** (`typedTabOk`): the right lift itself in the
orientation `false`, the right lift moved back over the untyped letters of the node in the orientation `true`. -/
def stripLift (j : ℕ) (b : Bool) (ρ : H) : H :=
  if b then (wordPerm T.σ (tabNodeLetters lo P j))⁻¹ * ρ else ρ

omit [Fintype H] in
/-- **The right lift is forced by the copy** at the lift `stripLift`. -/
theorem stripLift_spec (j : ℕ) (b : Bool) (ρ : H) :
    ρ = if b then wordPerm T.σ (tabNodeLetters lo P j) * stripLift T lo P j b ρ else stripLift T lo P j b ρ := by
  unfold stripLift
  cases b <;> simp

/-- **The key of the word table of an oracle node** `jb` read at the right lift `ρ`: the typed address of the copy of
the node at the lift `stripLift`, the orientation, the right lift `ρ` and the member `1`. -/
def stripNodeKey (jb : ℕ × Bool) (ρ : H) : ℕ × Bool × H × (RT.Perms ⋊[φ] H) :=
  (typedAddr jb.1 (stripLift T lo P jb.1 jb.2 ρ), jb.2, ρ, 1)

/-- **The key of the word table of a word subdivision** visited at the right lift `ρ`: the key of the node of its right
outer word. -/
def stripKey {n : ℕ} {S : CouponSignature n} (c : CExpr S) (ρ : H) : ℕ × Bool × H × (RT.Perms ⋊[φ] H) :=
  stripNodeKey T lo P (EvenProg.stripRightWord c) ρ

/-- **The key of a node passes the condition of the typed tables** exactly when the column is reached at the right lift,
the lift of the copy types the node and the letters of the node are lines and read as many slots as the sorts of the
start readers of their labels. -/
theorem stripNodeKey_tabOk (jb : ℕ × Bool) (ρ : H) (col : Fin M.blocks) :
    typedTabOk T lo st tw P Γ reached (stripNodeKey T lo P (φ := φ) jb ρ).1 (stripNodeKey T lo P (φ := φ) jb ρ).2.1
        (stripNodeKey T lo P (φ := φ) jb ρ).2.2.1 (stripNodeKey T lo P (φ := φ) jb ρ).2.2.2 col = true ↔
      reached ρ col ∧ TypesNode T lo st tw P jb.1 (stripLift T lo P jb.1 jb.2 ρ) ∧
        TabNodeLines T lo P (M := M) jb.1 ∧ TabNodeSorts T lo st P jb.1 := by
  unfold stripNodeKey
  dsimp only
  rw [typedTabOk_addr]
  have h1 : (1 : RT.Perms ⋊[φ] H) ∈ Γ := Γ.one_mem
  have hr : (1 : RT.Perms ⋊[φ] H).right = 1 := rfl
  rw [hr, mul_one, ← stripLift_spec T lo P]
  simp [h1]

variable (tl : Letter → H → Letter)

/-- **The key of a node is a node of the typed program** when the node is a node of the program. -/
theorem stripNodeKey_lt (jb : ℕ × Bool) (ρ : H) (hj : jb.1 < P.length) :
    (stripNodeKey T lo P (φ := φ) jb ρ).1 < (typedDecoProgram T lo tl P).length :=
  typedAddr_lt_length_deco T lo tl hj _

end Key

section Table

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters RT n H} {M : MoritaLines RT laws} (VC : WordClasses T M) {N q : ℕ} (P : DecoProgram)
  (rd : (Fin N → Fin q) → DecoReading RT) (Dom : (Fin N → Fin q) → Prop) (llift : ℕ → Bool → H → H)

end Table

end SymPlGH.Record.Direct
