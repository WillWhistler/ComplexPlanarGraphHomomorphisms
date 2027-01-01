module

public import SymPlGH.Paper.Section14PlusDiscEntNewCup
public import SymPlGH.Paper.Section14PlusDiscNodeTyping

/-!
# The right lift of a newly inserted cup at the letters of the expansion

Compute the output from the target of each subterm. This agrees with the output of its written-out
expression by the denotation of the parts. Thus the computation with the target permutation can use
the identity law on arbitrary words without requiring that every letter be listed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat ws a))
local notation "𝐟" => (fun a : Term Letter 𝐀 => 𝐅 (a.tgt 𝐊))

theorem tLift_at_tgt (h : PieceHyps Cat ws dimE) {t : Term Letter 𝐀} (ht : t.Typed 𝐊)
    (hd : PartsDen Cat ws t) (p : List Step) (l : H) :
    tLift 𝐨 t p l = tLift 𝐟 t p l := by
  induction t generalizing p l with
  | atom _ => simp [tLift]
  | ident _ => simp [tLift]
  | comp f g ihf ihg =>
    obtain ⟨hdf, hdg⟩ := partsDen_comp_iff.mp hd
    cases p with
    | nil => rfl
    | cons s p =>
      cases s with
      | compL => exact ihf ht.1 hdf p l
      | compR => exact ihg ht.2.1 hdg p l
      | _ => rfl
  | tensor f g ihf ihg =>
    obtain ⟨hdf, hdg⟩ := partsDen_tensor_iff.mp hd
    cases p with
    | nil => rfl
    | cons s p =>
      cases s with
      | tens_l =>
        have hg : 𝐨 g = 𝐟 g := congrArg (wordPerm T.σ) (flatten_letters h ht.2 hdg).2
        simp only [tLift, hg]
        exact ihf ht.1 hdf p _
      | tens_r => exact ihg ht.2 hdg p l
      | _ => rfl

theorem insertCup_typed_den (h : PieceHyps Cat ws dimE) {d : Disc Letter 𝐀} {n : ℕ} {X : Word}
    (hv : d.Valid 𝐊) (hd : PartsDen Cat ws (d.term 𝐊)) (hp : d.Placeable 𝐊 n) (hX : Cat.Listed X) :
    ((d.insertCup 𝐊 n X).term 𝐊).Typed 𝐊 ∧ PartsDen Cat ws ((d.insertCup 𝐊 n X).term 𝐊) := by
  have he := Disc.term_insertCup d n X hv hp
  obtain ⟨ht, -, ho⟩ := Disc.term_typed 𝐊 d hv
  have hf : Cat.Listed (d.front 𝐊) := ho ▸ hd.tgt_listed'
  refine ⟨?_, (Term.Equiv.partsDen he).mpr ?_⟩
  · have hs := Term.Equiv.sound (d := dimE) (kindsVal_pieceVal (pw := 𝐖) Cat ws) he
    exact hs.2.2.1.mpr ⟨ht, ⟨trivial, trivial, trivial⟩, ho.trans (src_frontCup 𝐊 n _ X).symm⟩
  · obtain ⟨hc, hs, ht', ls, lt⟩ := pieceDen_cup h hX
    exact partsDen_comp Cat ws hd (partsDen_tensor Cat ws
      (partsDen_ident Cat ws fun a ha => hf a (List.mem_of_mem_take ha))
      (partsDen_tensor Cat ws (partsDen_atom Cat ws (pieceVal_cden hc hs ht') ls lt)
        (partsDen_ident Cat ws fun a ha => hf a (List.mem_of_mem_drop ha))))

/-- The newly inserted cup is read at the lift moved by the suffix of the old front. -/
theorem insNew_tLift_at
    (h : PieceHyps Cat ws dimE)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (d : Disc Letter 𝐀) (n : ℕ) (X : Word) (l : H) (hv : d.Valid 𝐊)
    (hd : PartsDen Cat ws (d.term 𝐊)) (hp : d.Placeable 𝐊 n) (hn : n ≤ (d.front 𝐊).length)
    (hX : Cat.Listed X) :
    tLift 𝐨 ((d.insertCup 𝐊 n X).term 𝐊) (d.insNew 𝐊 n X) l =
      permLift (wordPerm T.σ (((d.front 𝐊).drop n).map P.X.letterOf)) l := by
  obtain ⟨ht, hd'⟩ := insertCup_typed_den h hv hd hp hX
  rw [tLift_at_tgt h ht hd']
  have happ : ∀ u v, 𝐅 (u ++ v) = 𝐅 v * 𝐅 u := by
    intro u v
    simp only [List.map_append, wordPerm_append]
  refine Disc.insNew_tLift (K := 𝐊) (out := 𝐟) (F := 𝐅) (okT := fun _ => True)
    (fun f g => happ _ _) (fun w => rfl) happ (by simp) ?_
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => ⟨trivial, trivial⟩) ?_ ?_
    d n X l hv trivial hp hn
  · intro Y
    rw [dualStr_eq]
    exact wordPerm_append_dualWord_one hσ Y
  · exact fun d hd _ => congrArg 𝐅 (Disc.term_typed 𝐊 d hd).2.2
  · exact fun b hb _ => congrArg 𝐅 (Body.term_typed 𝐊 b hb).2.2

end SymPlGH.Paper.Section14Record
