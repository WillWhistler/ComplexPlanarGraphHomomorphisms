module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerFitsTD
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeFlowsRoute
public import SymPlGH.Even.Direct.NodeReadsFlow

/-!
# The flow of an owner recipe at the typed datum from the flows of its atoms

Lemmas 14.34 and 14.37, read at the lifts.

The permutations of the words of a node and its leaves at a right lift pass from a node with its reads to the node
(`permsL_of_withReads`, `leavesL_of_withReads`), and from a composite or a tensor product to its arms, the first arm of
a tensor product at the left lift of the output of the second (`ownerInvL_comp`, `ownerInvL_tensor`). At the typed datum
the two readings of every junction agree (`junctionDenL_rdTD`) and every tensor product moves its first arm when its
second arm has its permutations composed and its leaves at its right lift (`tensorMoveFL_rdTD`), so an owner recipe
whose permutations compose and whose leaves are at its right lift flows off the pairs `free` when its atoms flow
(`recipeFlowsFL_ownerTD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The reads of a node -/

section Reads

variable {L : ExactFieldPresentation} {R RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (inProgram outP : CExpr R.signature → H) {φ : H →* MulAut RT.Perms} {d : ℕ} (code : RT.Perms ↪ Fin d)
  (leaf : ℕ → RT.Perms ⋊[φ] H)
  (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))

/-- **The permutations of a node with its reads compose when they compose with the reads.** -/
theorem permsL_of_withReads : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
    PermsL inProgram outP (withReads letter endOf e0 addr row pieces c) → PermsL inProgram outP c
  | [], _, h => h
  | st :: rest, c, h => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW] at h
      have h' := permsL_of_withReads rest _ h
      split_ifs at h'
      · exact h'.1
      · exact h'

/-- **The leaves of a node with its reads at a right lift are those of the node**, on the variables of the node. -/
theorem leavesL_of_withReads (base : ℕ) (ρ : H) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (c : CExpr R.signature) (y : List (Fin d)), y.length = nVars (withReads letter endOf e0 addr row pieces c) →
    LeavesL φ code inProgram outP leaf (withReads letter endOf e0 addr row pieces c) base y ρ →
    LeavesL φ code inProgram outP leaf c base (y.take (nVars c)) ρ
  | [], c, y, hy, h => by
      rw [show withReads letter endOf e0 addr row [] c = c from rfl] at hy
      rw [← hy, List.take_length]
      exact h
  | st :: rest, c, y, hy, h => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW] at h hy
      have h' := leavesL_of_withReads base ρ rest _ y hy h
      have hle := nVars_le_withReads letter endOf e0 addr row rest
        (if readPort endOf st ∈ row then
          .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c)
      split_ifs at h' hle
      · have h1 := h'.1
        rw [List.take_take, min_eq_left (by rw [nVars_comp_eq]; omega)] at h1
        exact h1
      · exact h'

end Reads

/-! ## The invariant of the recursion -/

section Invariant

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  {φ : H →* MulAut RT.Perms} {d : ℕ} (code : RT.Perms ↪ Fin d) (leaf : ℕ → RT.Perms ⋊[φ] H) (y : List (Fin d))

/-- **The invariant of an owner recipe at a node**: the permutations of its words compose and its leaves are at its
right lift, read off the tuple from the variable offset of the node. -/
def OwnerInvL (ρ : H) (r : Recipe) (_offW offV _offT : ℕ) (_ms : List AccTerm) : Prop :=
  PermsL inProgram outP (recipeC NT ws ra cutsAt r) ∧
    LeavesL φ code inProgram outP leaf (recipeC NT ws ra cutsAt r) offV
      ((y.drop offV).take (nVars (recipeC NT ws ra cutsAt r))) ρ

/-- The owner invariant of a composite gives those of its two factors. -/
theorem ownerInvL_comp (ρ : H) (f g : Recipe) (offW offV offT : ℕ) (ms : List AccTerm)
    (h : OwnerInvL inProgram outP ws NT ra cutsAt code leaf y ρ (.comp f g) offW offV offT ms) :
    OwnerInvL inProgram outP ws NT ra cutsAt code leaf y ρ f offW offV offT ms ∧
      OwnerInvL inProgram outP ws NT ra cutsAt code leaf y ρ g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms) := by
  obtain ⟨⟨pf, pg, -⟩, lf, lg⟩ := h
  have hn : nVars (recipeC NT ws ra cutsAt (.comp f g)) =
      nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := nVars_comp_eq _ _
  rw [hn, List.take_take, min_eq_left (Nat.le_add_right _ _)] at lf
  rw [hn, List.drop_take, List.drop_drop, Nat.add_sub_cancel_left] at lg
  exact ⟨⟨pf, lf⟩, pg, by simpa [nVars, Nat.add_comm] using lg⟩

/-- The owner invariant of a tensor gives those of its two factors. -/
theorem ownerInvL_tensor (ρ : H) (f g : Recipe) (offW offV offT : ℕ) (ms : List AccTerm)
    (h : OwnerInvL inProgram outP ws NT ra cutsAt code leaf y ρ (.tensor f g) offW offV offT ms) :
    OwnerInvL inProgram outP ws NT ra cutsAt code leaf y (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV offT
        (armIn NT ws ra cutsAt segs f g offV ms) ∧
      OwnerInvL inProgram outP ws NT ra cutsAt code leaf y ρ g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length) := by
  obtain ⟨⟨pf, pg, -⟩, lf, lg⟩ := h
  have hn : nVars (recipeC NT ws ra cutsAt (.tensor f g)) =
      nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := nVars_tensor_eq _ _
  rw [hn, List.take_take, min_eq_left (Nat.le_add_right _ _)] at lf
  rw [hn, List.drop_take, List.drop_drop, Nat.add_sub_cancel_left] at lg
  exact ⟨⟨pf, lf⟩, pg, by simpa [nVars, Nat.add_comm] using lg⟩

end Invariant

/-! ## The recipe at the typed datum -/

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (O : ℕ → SelWord RT)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ
local notation "𝓅𝓁" => fun (lam : H) (q : ℕ × Bool) => (permLift (outP (CExpr.identity q)) lam : H)

/-- **An owner recipe flows off the pairs `free` at the typed datum when its atoms flow** (Lemmas 14.34 and 14.37): at a
right lift where the recipe is in order (`RecipeNodeOKL`), its permutations compose and its leaves are at the lift, the
junctions agree and the tensor products move their first arms at the typed datum, so the recipe flows when every atom in
order, with its permutations composed, its leaves at its lift and an invariant `J` passed to the arms as the recursion
passes its arguments, flows. -/
theorem recipeFlowsFL_ownerTD (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hunlo : ∀ l a, untyped (T.lo l a) = a) (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hX : X.letterOf = lo) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (y : List (Fin d))
    (J : H → Recipe → ℕ → ℕ → ℕ → List AccTerm → Prop)
    (hJc : ∀ ρ f g offW offV offT ms, J ρ (.comp f g) offW offV offT ms →
      J ρ f offW offV offT ms ∧
        J ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW offV ms))
    (hJt : ∀ ρ f g offW offV offT ms, J ρ (.tensor f g) offW offV offT ms →
      J (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV offT (armIn NT ws ra cutsAt segs f g offV ms) ∧
        J ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length))
    (hatom : ∀ ρ r offW offV offT ms, (∀ f g, r ≠ .comp f g) → (∀ f g, r ≠ .tensor f g) →
      RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O (TurnLettersL T inProgram outP X ws letterCup)
        tabV rail TableOK ρ r offW offV ms →
      OwnerInvL inProgram outP ws NT ra cutsAt code leaf y ρ r offW offV offT ms → J ρ r offW offV offT ms →
      RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt
        segs cw cv 𝓡 P 𝓅𝓁 (AccTerm.eval leaf fr) y O ρ r offW offV offT ms) :
    ∀ (ρ : H) (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm),
      RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O (TurnLettersL T inProgram outP X ws letterCup)
        tabV rail TableOK ρ r offW offV ms →
      OwnerInvL inProgram outP ws NT ra cutsAt code leaf y ρ r offW offV offT ms → J ρ r offW offV offT ms →
      RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt
        segs cw cv 𝓡 P 𝓅𝓁 (AccTerm.eval leaf fr) y O ρ r offW offV offT ms := fun ρ r offW offV offT ms hN hI hJ =>
  recipeFlowsFL_of_nodes (T := T) (hreaders := hreaders) (code := code) (hr := hr) (act := act) (inProgram := inProgram)
    (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (carries := carries)
    (tabC := tabC) (tabF := tabF) (sm := sm) (free := free) (NT := NT) (ra := ra) (cutsAt := cutsAt) (segs := segs)
    (cw := cw) (cv := cv) (mr := 𝓡) (P := P) (pl := 𝓅𝓁) (ev := AccTerm.eval leaf fr) (y := y) (O := O)
    (Q := TurnLettersL T inProgram outP X ws letterCup) (tabV := tabV) (rail := rail) (TableOK := TableOK) (σ := T.σ)
    hout hws hrl hPW
    (fun ρ r offW offV offT ms => OwnerInvL inProgram outP ws NT ra cutsAt code leaf y ρ r offW offV offT ms ∧
      J ρ r offW offV offT ms)
    (fun ρ f g offW offV offT ms h => by
      obtain ⟨h1, h2⟩ :=
        ownerInvL_comp inProgram outP X ws letterCup NT ra cutsAt segs cw cv code leaf y ρ f g offW offV offT ms h.1
      obtain ⟨j1, j2⟩ := hJc ρ f g offW offV offT ms h.2
      exact ⟨⟨h1, j1⟩, h2, j2⟩)
    (fun ρ f g offW offV offT ms h => by
      obtain ⟨h1, h2⟩ :=
        ownerInvL_tensor inProgram outP X ws letterCup NT ra cutsAt segs code leaf y ρ f g offW offV offT ms h.1
      obtain ⟨j1, j2⟩ := hJt ρ f g offW offV offT ms h.2
      exact ⟨⟨h1, j1⟩, h2, j2⟩)
    (fun ρ r offW offV offT ms h0 h1 hN hI => hatom ρ r offW offV offT ms h0 h1 hN hI.1 hI.2)
    (fun ρ f g offW offV _ ms hN _ => junctionDenL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs
      (AccTerm.eval leaf fr) NT ra cutsAt cw cv carries tabV rail TableOK hout hX hPW ρ f g offW offV ms hN.2.1
      hN.2.2.1.1 hN.2.2.2)
    (fun ρ f g offW offV offT ms hN hI => by
      have hl : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        rw [hN.2.2.2]; exact List.length_append
      exact tensorMoveFL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs NT ra cutsAt carries code inProgram sm
        y hlt hunlo hin hout hX hws hrl hPW leaf fr ρ f g offV ms hN.2.1 (by omega)
        (ownerInvL_tensor inProgram outP X ws letterCup NT ra cutsAt segs code leaf y ρ f g offW offV offT ms hI.1).2.1
        (ownerInvL_tensor inProgram outP X ws letterCup NT ra cutsAt segs code leaf y ρ f g offW offV offT ms hI.1).2.2)
    ρ r offW offV offT ms hN ⟨hI, hJ⟩

end TD

end SymPlGH.Record.Direct
