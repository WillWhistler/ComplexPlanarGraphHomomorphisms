module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueLeg
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerTyping

/-!
# The caps on product vectors

Lemma 17.26 (the tree: the off-tree edges capped innermost first), Theorem 17.23. Each cap
evaluates two adjacent done legs of one edge: it multiplies by `[C = D]` for their classes `C`, `D`
and removes both (`runVec_caps`, with the factor `capFactor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open PlanarCounting.Statement
open scoped Matrix

variable {N : ℕ} {W : Type}
  {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)
  (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)
  (c₀ : Fin n)

/-- **The factor of the caps**: for each cap, `1` if the classes of the two legs it closes agree,
`0` otherwise. -/
def capFactor : List (ℕ × Bool) → List ℕ → List (Fin n) → 𝕜
  | _, [], _ => 1
  | done, e :: rest, cls =>
      (if cls.getD (done.findIdx fun x => x.1 = e) c₀ =
          cls.getD (done.findIdx (fun x => x.1 = e) + 1) c₀ then 1 else 0) *
        capFactor ((done.eraseIdx (done.findIdx fun x => x.1 = e)).eraseIdx
            (done.findIdx fun x => x.1 = e)) rest
          ((cls.eraseIdx (done.findIdx fun x => x.1 = e)).eraseIdx (done.findIdx fun x => x.1 = e))

/-- The value of a cap on a pair of classes. -/
def capG : List (Fin n) → Unit → 𝕜 × List (Fin n)
  | [C, D], _ => (if C = D then 1 else 0, [])
  | _, _ => (0, [])

variable {U : Fin n → Fin n → 𝕜} {wt : LineLetter N → Fin n → 𝕜} (hlaws : RoleLaws cc mat U wt)
include hlaws

/-- **The caps on product vectors.** -/
theorem runVec_caps : ∀ (caps : List ℕ) (done : List (ℕ × Bool)), CapsClose done caps →
    ∀ {ι : Type} [Fintype ι] (F : ι → 𝕜 × List (Fin n)), (∀ j, (F j).2.length = done.length) →
    runVec mat (done.map fun d => CompiledLetter.odd d.2)
        (vecOf cc (done.map fun d => CompiledLetter.odd d.2) F
          ((done.map fun d => CompiledLetter.odd d.2).map ρ.letter))
        ((capGroups (N := N) (W := W) done caps).flatMap (Group.layers ρ.words)) =
      some ⟨[], vecOf cc [] (fun j => ((F j).1 * capFactor c₀ done caps (F j).2, [])) []⟩
  | [], done, h, ι, _, F, hF => by
    have : done = [] := h
    subst this
    simp only [capGroups, List.flatMap_nil, List.map_nil, runVec, capFactor, mul_one]
    rw [show (fun j => ((F j).1, ([] : List (Fin n)))) = F from
      funext fun j => Prod.ext rfl (List.length_eq_zero_iff.mp (hF j)).symm]
    rfl
  | e :: rest, done, ⟨hlt, hopp, hrest⟩, ι, _, F, hF => by
    set i := done.findIdx (fun x => x.1 = e) with hi
    have hd : done.drop i = done[i] :: done[i + 1] :: done.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    have ha : done.getD i (0, false) = done[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < done.length by omega)]
    have hb : done.getD (i + 1) (0, false) = done[i + 1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [ha, hb] at hopp
    have hw : (done.map fun d => CompiledLetter.odd (N := N) d.2) =
        (done.take i).map (fun d => CompiledLetter.odd d.2) ++ (CompiledRole.cap (W := W) done[i].2).input ++
          (done.drop (i + 2)).map (fun d => CompiledLetter.odd d.2) := by
      have hsplit : done = done.take i ++ done[i] :: done[i + 1] :: done.drop (i + 2) := by
        rw [← hd, List.take_append_drop]
      conv_lhs => rw [hsplit]
      simp only [List.map_append, List.map_cons, CompiledRole.input, hopp, List.append_assoc,
        List.cons_append, List.nil_append]
    have hlen : ((done.take i).map (fun d => CompiledLetter.odd (N := N) d.2)).length = i := by
      simp; omega
    have hsplitF : ∀ j, (F j).2 = (F j).2.take i ++ [(F j).2.getD i c₀, (F j).2.getD (i + 1) c₀] ++
        (F j).2.drop (i + 2) := by
      intro j
      have hl := hF j
      have hd' : (F j).2.drop i = (F j).2.getD i c₀ :: (F j).2.getD (i + 1) c₀ :: (F j).2.drop (i + 2) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (F j).2.length by omega),
          List.getElem?_eq_getElem (show i + 1 < (F j).2.length by omega)]
      rw [List.append_assoc]
      conv_lhs => rw [← List.take_append_drop i (F j).2, hd']
      rfl
    have hcl : ∀ j, (F j).2.take i ++ (capG (𝕜 := 𝕜) [(F j).2.getD i c₀, (F j).2.getD (i + 1) c₀] ()).2 ++
        (F j).2.drop (i + 2) = (((F j).2.eraseIdx i).eraseIdx i) := fun j => by
      rw [eraseIdx_eraseIdx]; simp [capG]
    have ih := runVec_caps rest ((done.eraseIdx i).eraseIdx i) hrest
      (fun p : ι × Unit => ((F p.1).1 * (capG [(F p.1).2.getD i c₀, (F p.1).2.getD (i + 1) c₀] p.2).1,
        (F p.1).2.take i ++ (capG [(F p.1).2.getD i c₀, (F p.1).2.getD (i + 1) c₀] p.2).2 ++
          (F p.1).2.drop (i + 2)))
      (fun p => by rw [hcl p.1, eraseIdx_eraseIdx, eraseIdx_eraseIdx]; simp [hF p.1])
    simp only [capGroups, List.flatMap_cons]
    rw [runVec_append, ← hi, ha]
    have key := runVec_guarded cc mat ((done.take i).map (fun d => CompiledLetter.odd (N := N) d.2))
      ((done.drop (i + 2)).map (fun d => CompiledLetter.odd d.2)) (CompiledRole.cap (W := W) done[i].2)
      (fun j => (F j).1) (fun j => (F j).2.take i)
      (fun j => [(F j).2.getD i c₀, (F j).2.getD (i + 1) c₀]) (fun j => (F j).2.drop (i + 2))
      (fun j => by rw [sortCount_odds]; simp [hF j]) (fun j => by simp [CompiledRole.input, sortCount])
      capG (fun j t => rfl)
      (fun j => (hlaws.cap _ _ _).trans (funext fun x => by simp [vecOf, capG]; rfl))
    rw [hlen] at key
    have hF' : (fun j => ((F j).1, (F j).2.take i ++ [(F j).2.getD i c₀, (F j).2.getD (i + 1) c₀] ++
        (F j).2.drop (i + 2))) = F := funext fun j => Prod.ext rfl (hsplitF j).symm
    rw [hF'] at key
    rw [hw, key, Option.bind_some]
    dsimp only
    have hw2 : (done.take i).map (fun d => CompiledLetter.odd (N := N) d.2) ++
        (CompiledRole.cap (W := W) done[i].2).output ρ.words ++
          (done.drop (i + 2)).map (fun d => CompiledLetter.odd d.2) =
        ((done.eraseIdx i).eraseIdx i).map (fun d => CompiledLetter.odd d.2) := by
      rw [eraseIdx_eraseIdx]; simp [CompiledRole.output]
    rw [hw2]
    refine ih.trans ?_
    congr 2
    funext x
    simp only [vecOf, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, capFactor,
      ← hi, capG, eraseIdx_eraseIdx, List.append_nil]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

end SymPlGH.Evaluation.Ordinary.TypedRecord
