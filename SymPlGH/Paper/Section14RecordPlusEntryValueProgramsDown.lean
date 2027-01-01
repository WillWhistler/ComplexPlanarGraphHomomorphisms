module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsUp

/-!
# The leaves of an expression with their regions from the records, top down (Section 14.10, Lemma 14.47;
Lemma 14.37)

The records of the tokens (`brecs`), read backwards, visit every node before its arms, the second arm first. One
pass with a stack of contexts (right lift, region, product, place of the next composite) and a buffer for the letters
of a selection (`tdStep`) lists the leaves with their regions (`foldl_tdStep`): it is `emitT`. The factor of a tensor
product is read off the summaries of its arms (`tensorFac`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Down

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) (X : CompressedExpansion R₀.signature) (ws : WordProgram) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- **The factor of a tensor product from the summaries of its arms**, at its right lift `ρ`. -/
def tensorFac (f g : Sm RT H) (ρ : H) : RT.Perms ⋊[actHom hτ.act hτ.mul] H :=
  ⟨g.2 ρ, (permLift g.1.2 ρ)⁻¹ * f.1.1 * (g.1.1 * f.1.1)⁻¹ * ρ⟩

variable (H) in
/-- A context of the pass: the right lift, the region, its product and the place of the next composite. -/
abbrev TCtxV (V : Type) := H × (Option ℕ × (V × ℕ))

variable (H) in
/-- The state of the pass: the stack of contexts, the buffer of letters and the leaves so far. -/
abbrev TDV (V : Type) := List (TCtxV H V) × (List CToken × List (LeafE H V))

/-- The context of no node. -/
def tctxVDflt : TCtxV H (RT.Perms ⋊[actHom hτ.act hτ.mul] H) := (1, (none, (1, 0)))

/-- **One step of the pass**, at a record and the number `n` of tokens. -/
def tdStep (s : TDV H (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (x : RecT RT H × ℕ) :
    TDV H (RT.Perms ⋊[actHom hτ.act hτ.mul] H) :=
  let r := x.1
  let n := x.2
  let t := r.1
  let c := s.1.getD 0 (tctxVDflt hτ)
  let rest := s.1.drop 1
  if t.1 = 7 then (s.1, (t :: s.2.1, s.2.2))
  else if t.1 = 8 then
    ((c.1, (some (min c.2.2.2 n), (1, min (c.2.2.2 + 1 + r.2.2.2) n))) ::
      (c.1, (c.2.1, (c.2.2.1, c.2.2.2 + 1))) :: rest, s.2)
  else if t.1 = 9 then
    ((c.1, (c.2.1.map (min · n), (c.2.2.1, min (c.2.2.2 + r.2.2.2) n))) ::
      (permLift r.2.2.1.2.1.2 c.1,
        (c.2.1, (tensorFac hτ r.2.2.1.1 r.2.2.1.2 c.1 * c.2.2.1, c.2.2.2))) :: rest, s.2)
  else (rest, ([], (r.2.1, (c.1, (c.2.1, (c.2.2.1, t :: s.2.1)))) :: s.2.2))

theorem tensorFac_smOf (y : List (Fin d)) (v : ℕ) (f g : CExpr R₀.signature) (ρ : H) :
    tensorFac hτ (smOf T X ws code act y v f) (smOf T X ws code act y (v + nVars f) g) ρ =
      tensorFactor hτ code (inPC T X ws) (outPC T X ws) y ρ f g v := by
  simp only [tensorFac, tensorFactor, smOf]
  congr 2
  simp only [inPC, inLettersC, wordPerm_append]

theorem foldl_tdStep_letters (n : ℕ) (rest : List (RecT RT H)) (cs : List (TCtxV H (RT.Perms ⋊[actHom hτ.act hτ.mul] H)))
    (out : List (LeafE H (RT.Perms ⋊[actHom hτ.act hτ.mul] H))) :
    ∀ (ls : List (Fin R₀.letters)) (buf : List CToken),
    ((ls.map fun a => ((CExpr.letterTok a, 0, recDflt RT H) : RecT RT H)).reverse ++ rest).foldl
        (fun s r => tdStep hτ s (r, n)) (cs, (buf, out)) =
      rest.foldl (fun s r => tdStep hτ s (r, n)) (cs, (ls.map CExpr.letterTok ++ buf, out))
  | [], buf => by simp
  | a :: ls, buf => by
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [foldl_tdStep_letters n _ cs out ls buf]
      simp only [List.foldl_cons]
      congr 1

/-- **The pass over the records of a node, read backwards, lists its leaves with their regions.** -/
theorem foldl_tdStep (y : List (Fin d)) (n : ℕ) : ∀ (c : CExpr R₀.signature) (v o : ℕ) (ρ : H) (b : Option ℕ)
    (acc : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (rank : ℕ) (cs : List (TCtxV H (RT.Perms ⋊[actHom hτ.act hτ.mul] H)))
    (out : List (LeafE H (RT.Perms ⋊[actHom hτ.act hτ.mul] H))) (rest : List (RecT RT H)),
    rank + nComps c ≤ n → (∀ r, b = some r → r ≤ n) →
    ((brecs T X ws code act y v o c).reverse ++ rest).foldl (fun s r => tdStep hτ s (r, n))
        ((ρ, (b, (acc, rank))) :: cs, ([], out)) =
      rest.foldl (fun s r => tdStep hτ s (r, n))
        (cs, ([], emitT hτ code (inPC T X ws) (outPC T X ws) y ρ v o b acc rank c ++ out))
  | .comp f g, v, o, ρ, b, acc, rank, cs, out, rest, hr, hb => by
      simp only [nComps] at hr
      simp only [brecs, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append, List.foldl_cons,
        List.append_assoc]
      have h1 : tdStep hτ ((ρ, (b, (acc, rank))) :: cs, ([], out))
          ((compTok, 0, ((smOf T X ws code act y v f, smOf T X ws code act y (v + nVars f) g), nComps f)), n) =
          ((ρ, (some rank, (1, rank + 1 + nComps f))) :: (ρ, (b, (acc, rank + 1))) :: cs, ([], out)) := by
        simp only [tdStep, compTok, show (8 : ℕ) ≠ 7 by decide, ite_false, ite_true, List.getD_cons_zero,
          List.drop_one, List.tail_cons, minL (show rank ≤ n by omega), minL (show rank + 1 + nComps f ≤ n by omega)]
      rw [h1, List.nil_append, foldl_tdStep y n g _ _ ρ (some rank) 1 (rank + 1 + nComps f) _ out _ (by omega)
        (fun r hr' => by simp at hr'; omega),
        foldl_tdStep y n f v o ρ b acc (rank + 1) cs _ rest (by omega) hb]
      simp only [emitT, List.append_assoc]
  | .tensor f g, v, o, ρ, b, acc, rank, cs, out, rest, hr, hb => by
      simp only [nComps] at hr
      simp only [brecs, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append, List.foldl_cons,
        List.append_assoc]
      have hbm : b.map (min · n) = b := by
        cases b with
        | none => rfl
        | some r => simp [minL (hb r rfl)]
      have h1 : tdStep hτ ((ρ, (b, (acc, rank))) :: cs, ([], out))
          ((tensTok, 0, ((smOf T X ws code act y v f, smOf T X ws code act y (v + nVars f) g), nComps f)), n) =
          ((ρ, (b, (acc, rank + nComps f))) ::
            (permLift (outPC T X ws g) ρ, (b, (tensorFactor hτ code (inPC T X ws) (outPC T X ws) y ρ f g v * acc,
              rank))) :: cs, ([], out)) := by
        simp only [tdStep, tensTok, show (9 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 8 by decide, ite_false, ite_true,
          List.getD_cons_zero, List.drop_one, List.tail_cons, minL (show rank + nComps f ≤ n by omega), hbm,
          tensorFac_smOf]
        rfl
      rw [h1, List.nil_append, foldl_tdStep y n g _ _ ρ b acc (rank + nComps f) _ out _ (by omega) hb,
        foldl_tdStep y n f v o _ b _ rank cs _ rest (by omega) hb]
      simp only [emitT, List.append_assoc]
  | .select ls, v, o, ρ, b, acc, rank, cs, out, rest, _, _ => by
      simp only [brecs, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [foldl_tdStep_letters hτ n _ _ out ls []]
      simp only [List.foldl_cons, List.append_nil]
      congr 1
  | .occ _, v, o, ρ, b, acc, rank, cs, out, rest, _, _ | .read _, v, o, ρ, b, acc, rank, cs, out, rest, _, _
  | .table _ _ _, v, o, ρ, b, acc, rank, cs, out, rest, _, _
  | .identity _, v, o, ρ, b, acc, rank, cs, out, rest, _, _ | .cup _, v, o, ρ, b, acc, rank, cs, out, rest, _, _
  | .cap _, v, o, ρ, b, acc, rank, cs, out, rest, _, _ => by
      simp only [brecs, List.reverse_singleton, List.singleton_append, List.foldl_cons]
      congr 1

end Down

end SymPlGH.Paper.Section14Record
