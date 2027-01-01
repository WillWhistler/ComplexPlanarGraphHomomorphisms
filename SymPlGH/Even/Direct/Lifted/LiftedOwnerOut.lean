module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerClauses
public import SymPlGH.Even.Direct.OwnerReads
public import SymPlGH.Even.Direct.NodeLiveCoupon
public import SymPlGH.Even.Direct.RecipeLettersCut
public import SymPlGH.Even.Direct.OwnerJunction

/-!
# The output permutation of a node with its reads

Lemma 14.34, read at the lifts.

When the permutation of the output of every expression is that of its output letters, the permutation of a row is
that of the letters of its word (`rowPermL_wordPerm`, `s(UV) = s(V) s(U)`), and a node whose output letters are those
of its row keeps, with its reads, the permutation of its row (`outProgram_withReadsL`). An owner typed by segments whose
targets are the ports of its row has the permutation of its row (`outProgram_ownerL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] (σ : Fin R₀.letters → H)
  (outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)

/-- **The permutation of a row is that of the letters of its word.** -/
theorem rowPermL_wordPerm (houtP : ∀ c, outP c = wordPerm σ (outLettersC X ws c)) :
    ∀ row : List (ℕ × Bool), rowPermL outP addr row = wordPerm σ ((rowWord ws addr row).map X.letterOf)
  | [] => rfl
  | q :: row => by
      rw [rowPermL, rowPermL_wordPerm houtP row, portPermL, houtP, rowWord_cons, List.map_append, wordPerm_append]
      rfl

/-- **A node whose output letters are those of its row has, with its reads, the permutation of its row.** -/
theorem outProgram_withReadsL (houtP : ∀ c, outP c = wordPerm σ (outLettersC X ws c))
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (carries : Fin R₀.signature.coupons → Bool) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (row : List (ℕ × Bool)) (he0 : portWordAt ws (e0, false) = []) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (c : CExpr R₀.signature) (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hout : outLettersC X ws c = (rowWord ws addr row).map X.letterOf) :
    outP (withReads letter endOf e0 addr row pieces c) = rowPermL outP addr row := by
  rw [rowPermL_wordPerm σ outP X ws addr houtP, houtP,
    (withReads_links X ws letterCup carries (fun _ _ _ => []) (fun _ _ _ => []) letter endOf e0 addr row he0 pieces c
      hpieces hout).1, hout]

/-- **An owner with its reads has the permutation of its row** (Lemma 14.34): its recipe is typed by segments, the
targets of its recipe are the segments of the ports of its row, and every ribbon of the row is decorated by its
segments. -/
theorem outProgram_ownerL (houtP : ∀ c, outP c = wordPerm σ (outLettersC X ws c)) (NT : NodeTables R₀.signature)
    (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (carries : Fin R₀.signature.coupons → Bool) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) (r : SymPlGH.Record.Direct.Expr)
    (hW : WordsOK NT ws ra cutsAt segsAt P X carries r) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool)
    (e0 : ℕ) (row : List (ℕ × Bool)) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (htgt : (r.segTgt segsAt ra).map segKey = (row.flatMap (portSegsAt segsAt addr)).map segKey)
    (hrib : ∀ q ∈ row, segDecoWord P (segsAt (addr q.1)) = P.word (addr q.1)) :
    outP (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) = rowPermL outP addr row :=
  outProgram_withReadsL σ outP X ws addr houtP letterCup carries letter endOf e0 row he0 pieces _ hpieces (by
    rw [(letters_recipeC_cuts NT ws ra cutsAt segsAt P X carries hws hrl r hW).2.1, segDecoWord_congr_key P htgt,
      segDecoWord_ports X P ws segsAt addr hws row hrib])

end SymPlGH.Record.Direct
