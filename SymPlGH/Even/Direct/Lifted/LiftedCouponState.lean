module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerOut
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeFit
public import SymPlGH.Even.Direct.TypingMarksRoute

/-!
# A coupon node in order at the lifts

Lemma 14.34, read at the lifts.

A coupon node with no input and its reads carries the empty word to the word of its output layer at every right lift,
when the tuple reads at its output layer the slots of the row and every read layer reads its letter at the position
of the row (`flowAtL_coupon`). It is then in order at the lifts (`stateOK_couponL`): it has no turns, its oracle is
empty and fits, and its output has the permutation of its row.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  {ρ : H}
  (sm : Fin R₀.letters → Bool)

/-- **A coupon node with no input and its reads carries the empty word to its row at a right lift** (Lemma 14.34 at the
lifts): the tuple reads at the output layer of the coupon the slots of the row `A`, and every read layer reads its
letter at the position of the row at its block `Y st`. -/
theorem flowAtL_coupon (hact1 : ∀ t, act t 1 = 1) (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = [])
    (noCarry : carries k = false) (ρ : H)
    (hcl : ∀ g (τ : TSel R₀.readerCount), TSel.letters τ = R₀.signature.input k →
      (couponOutL ρ k g τ).length = (R₀.signature.output k).length)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (A : SelWord RT) (yk : Fin d) (yo : List (Fin d))
    (hB : SlotsOf (ls := R₀.signature.output k) yo A) (t : List (Fin d)) (ht : t = [])
    (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d))
    (hY : ∀ st ∈ pieces, readPort endOf st ∈ row →
      (Y st).length =
        nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ∧
      ReadsAtL ws sm (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
        (Y st) (R₀.signature.output k) A) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ
      (withReads letter endOf e0 addr row pieces (occExpr k))
      ((yk :: yo) ++ (pieces.filter fun st => decide (readPort endOf st ∈ row)).flatMap Y) t []
      (R₀.signature.output k) [] A := by
  subst ht
  have h0 : SlotsOf (ls := R₀.signature.input k) ([] : List (Fin d)) ([] : SelWord RT) := by
    rw [hin]; exact ⟨rfl, rfl, fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp)⟩
  have h1 := flowAtL_occExpr T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm k noCarry
    hcl (by rw [hin]; intro a ha; exact absurd ha List.not_mem_nil) [] yo yk [] [] A h0 hB
  rw [hin, List.nil_append] at h1
  refine flowAtL_withReads T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm hact1 letter
    endOf e0 addr row ρ [] _ [] A Y pieces hY (occExpr k) (yk :: yo) [] ?_ rfl h1
  rw [nVars_occExpr, hin]
  simp only [List.length_cons, List.length_nil, hB.1]
  omega

/-- **A coupon node is in order at the lifts** (Lemma 14.34, read at the lifts): a coupon
with no input whose output is the word of its row, with its reads and no turns; at every right lift and every reading
of its variables the tuple reads at the output layer the slots of the row read at the lifts and every read layer reads
its letter at the position of the row. -/
theorem stateOK_couponL (houtP : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hact1 : ∀ t, act t 1 = 1)
    (hw0 : ∀ ρ J, wv ρ J (.lit []) = []) (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = [])
    (noCarry : carries k = false)
    (hcl : ∀ ρ g (τ : TSel R₀.readerCount), TSel.letters τ = R₀.signature.input k →
      (couponOutL ρ k g τ).length = (R₀.signature.output k).length)
    (hun : ∀ a ∈ R₀.signature.output k, sm a = false)
    (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (he0 : portWordAt ws (e0, false) = []) (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hout : R₀.signature.output k = (rowWord ws addr row).map X.letterOf)
    (mss : List (List AccTerm)) (inner : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (runs : List.Forall₂ (fun q ms => ms.length = (segsAt (addr q.1)).length) row mss)
    (vars : ∀ e ∈ inner, e.2.2 < nVars (occExpr (S := R₀.signature) k))
    (hflow : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)),
      Adm ρ (withReads letter endOf e0 addr row pieces (occExpr k)) leaf fr →
      Rd ρ leaf (withReads letter endOf e0 addr row pieces (occExpr k)) y →
      (∀ e ∈ inner ++ readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces (occExpr k),
        Cr ρ (withReads letter endOf e0 addr row pieces (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
      ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
        y = (yk :: yo) ++ (pieces.filter fun st => decide (readPort endOf st ∈ row)).flatMap Y ∧
        SlotsOf (ls := R₀.signature.output k) yo
          (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss (AccTerm.eval leaf fr)) ∧
        ∀ st ∈ pieces, readPort endOf st ∈ row →
          (Y st).length =
            nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ∧
          ReadsAtL ws sm (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
            (Y st) (R₀.signature.output k)
            (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss (AccTerm.eval leaf fr))) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      (fun e => segPairs (segsAt (addr e))) addr Rd Cr ρ row
      (withReads letter endOf e0 addr row pieces (occExpr k), mss, [],
        inner ++ readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces (occExpr k)) := by
  obtain ⟨hruns, hkeys, hvars⟩ := clauses_withReadsL P ws segsAt addr letter endOf e0 row pieces (occExpr k) mss []
    inner runs List.nodup_nil (fun _ h => absurd h List.not_mem_nil) vars
  have hO : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (j : ℕ),
      nodeOL mr outP wv ρ leaf fr (withReads letter endOf e0 addr row pieces (occExpr k), mss, [],
        inner ++ readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces (occExpr k)) j = [] :=
    fun ρ leaf fr j => wordLiftAtL_forall outP wv (Q := fun f => f (.lit []) = []) (fun ρ J => hw0 ρ J) ρ _ j
  refine elimStateOKL_of_flowAt T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm
    wv pl _ addr Rd Cr sm row _ hruns hkeys hvars
    (outProgram_withReadsL T.σ outP X ws addr houtP letterCup carries letter endOf e0 row he0 pieces _ hpieces
      (by rw [← hout]; rfl))
    (fun ρ leaf fr _ => oracleFitsL_withReads outP (SelAlg.explicit RT) _ (fun q => rfl) (fun _ _ _ => trivial)
      letter endOf e0 addr row ρ pieces _ (by simp [occExpr, OracleFitsL]) fun j _ => by rw [hO]; rfl)
    _ hun fun ρ leaf fr y hAd hRd hCr => ?_
  obtain ⟨yk, yo, Y, hy, hB, hY⟩ := hflow ρ leaf fr y hAd hRd hCr
  rw [hy]
  exact flowAtL_coupon T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF addr sm hact1 k hin
    noCarry ρ (hcl ρ) letter endOf e0 row pieces _ yk yo hB _
    (by rw [oracleTurns_withReads hr _ letter endOf e0 addr row pieces _ fun j _ => hO ρ leaf fr j]; rfl) Y hY
