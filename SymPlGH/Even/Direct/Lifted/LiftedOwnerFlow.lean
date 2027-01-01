module

public import SymPlGH.Even.Direct.Lifted.LiftedRecipeAtoms2

/-!
# The read layers and the compiled caps of an owner at the lifts

Lemma 14.34, read at the lifts.

The read layers of a node are trees of readers with no turn slots (`isReadTree_readLayer`, `nTurns_readTree`), so a
node with its reads carries the row of its ports to itself at every lift when every reader reads its letter at the
position of the row (`flowAtL_withReads`). A compiled cap with the read layers of its cuts is an atom of the flow of a
recipe (`recipeFlowsL_cutCap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Trees

variable {n : ℕ} {S : CouponSignature n}

/-- A read piece is a read tree. -/
theorem isReadTree_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    IsReadTree (readPiece (S := S) a u) := by
  simp [readPiece, IsReadTree]

/-- A read layer over a read tree is a read tree. -/
theorem isReadTree_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S} (hp : IsReadTree piece) :
    ∀ row : List (ℕ × Bool), IsReadTree (readLayer e0 addr q0 piece row)
  | [] => trivial
  | q :: row => by
      refine ⟨?_, isReadTree_readLayer e0 addr q0 hp row⟩
      split_ifs
      · exact hp
      · trivial

end Trees

section Turns

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **A tree of readers has no turn slots.** -/
theorem nTurns_readTree : ∀ c : CExpr R.signature, IsReadTree c → nTurns X ws letterCup c = 0
  | .identity _, _ => rfl
  | .read _, _ => rfl
  | .comp f g, h => by
      simp only [nTurns, wordCoords, List.length_append, List.length_map] at *
      have := nTurns_readTree f h.1
      have := nTurns_readTree g h.2
      simp only [nTurns] at *
      omega
  | .tensor f g, h => by
      simp only [nTurns, wordCoords, List.length_append, List.length_map] at *
      have := nTurns_readTree f h.1
      have := nTurns_readTree g h.2
      simp only [nTurns] at *
      omega

end Turns

section Reads

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)

/-- **A node with its reads carries its input to the row of its ports at the lifts** (Lemma 14.34): when
the node carries it to a word agreeing with the row `A`, and every read layer reads its letter at the position of the
row at its block `Y st` of the tuple. -/
theorem flowAtL_withReads (hact1 : ∀ t, act t 1 = 1) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool)
    (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (ρ : H) (u U : List (Fin R₀.letters)) (Ain A : SelWord RT)
    (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))), (∀ st ∈ pieces, readPort endOf st ∈ row →
      (Y st).length =
        nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ∧
      ReadsAtL ws sm (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
        (Y st) U A) →
    ∀ (c : CExpr R₀.signature) (yc tc : List (Fin d)),
      yc.length = nVars c → tc.length = nTurns X ws letterCup c →
      FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ c yc tc u U Ain A →
      FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ
        (withReads letter endOf e0 addr row pieces c)
        (yc ++ (pieces.filter fun st => decide (readPort endOf st ∈ row)).flatMap Y) tc u U Ain A
  | [], _, c, yc, tc, _, _, h => by simpa [withReads] using h
  | st :: pieces, hY, c, yc, tc, hyc, htc, h => by
      have hw : withReads letter endOf e0 addr row (st :: pieces) c =
          withReads letter endOf e0 addr row pieces (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp [withReads, List.foldl_cons]
      rw [hw]
      by_cases hm : readPort endOf st ∈ row
      · simp only [hm, ↓reduceIte, List.filter_cons, decide_true, List.flatMap_cons, ← List.append_assoc]
        obtain ⟨hl, hR⟩ := hY st List.mem_cons_self hm
        have hlay : IsReadTree (readLayer (S := R₀.signature) e0 addr (readPort endOf st)
            (readPieceOf letter endOf st) row) :=
          isReadTree_readLayer e0 addr _ (isReadTree_readPiece _ _) row
        have hL := flowAtL_readTree T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm hact1
          hlay ρ (Y st) [] U A hR
        have hC := flowAtL_comp hyc htc h hL
        rw [List.append_nil] at hC
        refine flowAtL_withReads hact1 letter endOf e0 addr row ρ u U Ain A Y pieces
          (fun st' h' => hY st' (List.mem_cons_of_mem _ h')) _ _ _ ?_ ?_ hC
        · simp [nVars_comp_eq, hyc, hl]
        · simp only [nTurns, wordCoords, List.length_append, List.length_map] at htc ⊢
          have := nTurns_readTree X ws letterCup _ hlay
          simp only [nTurns] at this
          omega
      · simp only [hm, ↓reduceIte, List.filter_cons, decide_false]
        exact flowAtL_withReads hact1 letter endOf e0 addr row ρ u U Ain A Y pieces
          (fun st' h' => hY st' (List.mem_cons_of_mem _ h')) c yc tc hyc htc h

/-- **A tree of readers before a node**: it reads its letters at the positions of the input and leaves the input. -/
theorem flowAtL_readTree_comp_left (hact1 : ∀ t, act t 1 = 1) {ρ : H} {f g : CExpr R₀.signature}
    {yf yg tg : List (Fin d)} {u v : List (Fin R₀.letters)} {A B : SelWord RT} (hf : IsReadTree f)
    (hyf : yf.length = nVars f) (hR : ReadsAtL ws sm f yf u A)
    (hg : FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ g yg tg u v A B) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (.comp f g) (yf ++ yg) tg
      u v A B := by
  have h := flowAtL_comp (tf := []) hyf (by rw [nTurns_readTree X ws letterCup f hf]; rfl)
    (flowAtL_readTree T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm hact1 hf ρ yf [] u A
      hR) hg
  simpa using h

/-- **A tree of readers after a node**: it reads its letters at the positions of the output and leaves the output. -/
theorem flowAtL_readTree_comp_right (hact1 : ∀ t, act t 1 = 1) {ρ : H} {f g : CExpr R₀.signature}
    {yf yg tf : List (Fin d)} {u v : List (Fin R₀.letters)} {A B : SelWord RT} (hyf : yf.length = nVars f)
    (htf : tf.length = nTurns X ws letterCup f)
    (hf' : FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ f yf tf u v A B)
    (hg : IsReadTree g) (hR : ReadsAtL ws sm g yg v B) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (.comp f g) (yf ++ yg) tf
      u v A B := by
  have h := flowAtL_comp (tg := []) hyf htf hf'
    (flowAtL_readTree T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm hact1 hg ρ yg [] v B
      hR)
  simpa using h

end Reads

end SymPlGH.Record.Direct
