module

public import SymPlGH.Even.Direct.Lifted.LiftedTensorMove
public import SymPlGH.Even.Direct.Lifted.LiftedElimMoveTD
public import SymPlGH.Even.Direct.Lifted.LiftedSegLettersTD
public import SymPlGH.Even.Direct.Lifted.LiftedRootTerm

/-!
# The move of the first arm of a tensor product at the typed datum

Lemma 14.37, read at the typed datum (Lemma 14.24).

At the typed datum a member twisted by `h` reads at the lift moved on the right by `h` (`twistReads_td`), the words of
a recipe read from the left lifts of their words have their typed letters (`segLettersL_rdTD`), and the list of the
second arm of a tensor product is its top label followed by its twist (`eval_rootTerm_lifted`). So the tensor clause of
`RecipeFlowsL` holds at every tensor product of a recipe typed by segments whose second arm has the permutations of
its words composed and its leaves at its right lift (`tensorMoveL_rdTD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters)
variable [Fintype H] {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)

/-- **The members at the typed datum read twisted at the moved lift** (`TwistReads` for `rdTD`). -/
theorem twistReads_rdTD [RT.PrincipalReaders]
    (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hunlo : ∀ l a, untyped (T.lo l a) = a) :
    TwistReads (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) SemidirectProduct.inr (fun (l : H) (h : H) => l * h) :=
  twistReads_td T lo tl hreaders hτ _ pv hlt
    (start_tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ hunlo)

variable {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (sm : Fin R₀.letters → Bool) (PW : ℕ → DecoWord) (y : List (Fin d))

/-- **The tensor clause of `RecipeFlowsL` at the typed datum** (Lemmas 14.24 and 14.37): the members read
at the typed datum, the words of the recipe read from the left lifts of their words, the variables read at the leaves
and the frames, at a tensor product whose arms have the permutations of their source ports, whose second arm has the
permutations of its words composed and its leaves at its right lift, and whose first arm has its source words labelled
by their segments and its members. -/
theorem tensorMoveL_rdTD [RT.PrincipalReaders]
    (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hX : X.letterOf = lo)
    (hPW : ∀ a, (PW a).map Prod.fst = ws.word a) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (f g : Expr) (offV : ℕ) (ms : List AccTerm) (ρ : H)
    (hperm : PermsL inProgram outP (recipeC NT ws ra cutsAt g))
    (hleaf : LeavesL (actHom hτ.act hτ.mul) code inProgram outP leaf (recipeC NT ws ra cutsAt g)
      (offV + nVars (recipeC NT ws ra cutsAt f))
      ((y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g))) ρ)
    (hinf : inProgram (recipeC NT ws ra cutsAt f) = rowPermL outP id (srcPorts ra f))
    (hing : inProgram (recipeC NT ws ra cutsAt g) = rowPermL outP id (srcPorts ra g))
    (hseg : ∀ q ∈ srcPorts ra f, segDecoWord P (segs q.1) = PW q.1)
    (hms : (f.segSrc segs ra).length ≤ ms.length) :
    ∀ τ' : TSel R₀.readerCount, SelAgreeL sm (sideLetters X ws (srcPorts ra f)) τ'
        (sideDenL (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) P outP
          (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) segs
          (permLift (rowPermL outP id (srcPorts ra g)) ρ) (srcPorts ra f)
          (ms.take (f.segSrc segs ra).length) (AccTerm.eval leaf fr)) →
      SelAgreeL sm (sideLetters X ws (srcPorts ra f))
        (T.moveSel R₀.readerCount hreaders
          (topCL code act inProgram outP (recipeC NT ws ra cutsAt g)
            ((y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g))) ρ)
          (permLift (inProgram (recipeC NT ws ra cutsAt f)) (permLift (outP (recipeC NT ws ra cutsAt g)) ρ)) τ')
        (sideDenL (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) P outP
          (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) segs
          (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) (srcPorts ra f)
          (armIn NT ws ra cutsAt segs f g offV ms) (AccTerm.eval leaf fr)) := by
  have hroot := eval_rootTerm_lifted (actHom hτ.act hτ.mul) code inProgram outP leaf fr (recipeC NT ws ra cutsAt g) _ _ ρ
    hperm hleaf
  have hev : ∀ m, AccTerm.eval leaf fr
      (AccTerm.mul (rootTerm (recipeC NT ws ra cutsAt g) (offV + nVars (recipeC NT ws ra cutsAt f))) m) =
      SemidirectProduct.inl (topCL code act inProgram outP (recipeC NT ws ra cutsAt g)
        ((y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g))) ρ) *
        (SemidirectProduct.inr (permTwist (inProgram (recipeC NT ws ra cutsAt g)) (outP (recipeC NT ws ra cutsAt g)) ρ) *
          AccTerm.eval leaf fr m) := by
    intro m
    show AccTerm.eval leaf fr (rootTerm (recipeC NT ws ra cutsAt g) (offV + nVars (recipeC NT ws ra cutsAt f))) *
      AccTerm.eval leaf fr m = _
    rw [hroot, mul_assoc]
    rfl
  have hsrc : (f.segSrc segs ra).length = ((srcPorts ra f).flatMap (portSegsAt segs id)).length := by
    rw [segSrc_eq_flatMap ra segs f]
  have hlet := letters_sideDenL T (mr := rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) P outP
    (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H))
    segs (AccTerm.eval leaf fr) X ws PW hout
    (segLettersL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ hlt outP X ws hX segs PW hPW)
    (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) (srcPorts ra f) (armIn NT ws ra cutsAt segs f g offV ms) hseg
    (by simp only [armIn, List.length_map, List.length_take]; omega)
  rw [← hinf] at hlet
  exact tensorMoveL_of_twist T hreaders sm P outP
    (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) segs (AccTerm.eval leaf fr)
    code act inProgram X ws NT ra cutsAt y
    (twistReads_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ hlt hunlo) f g offV ms ρ hev
    (fun lam q h => mul_assoc (outP (.identity q))⁻¹ lam h) hing hlet

end SymPlGH.Record.Direct
