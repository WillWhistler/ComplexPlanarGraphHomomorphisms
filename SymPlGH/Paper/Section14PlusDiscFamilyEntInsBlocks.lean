module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntInsNew
public import SymPlGH.Paper.Section14PlusDiscEntFixedAt
public import SymPlGH.Paper.Section14PlusDiscNodeChildExact

/-!
# The right lifts of all the cups of the blocks placed in a disc

The suffix after the place of the next cup begins with the dual of the block just placed.
The right lift of that cup therefore advances by the permutation of the block. The entry
of each cup keeps this lift through all later insertions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat ws a))

theorem insCup_mid_lift
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {da : Disc Letter 𝐀} {n : ℕ} (hp : da.Placeable 𝐊 n) (hn : n ≤ (da.front 𝐊).length)
    (X : Word) (l : H) :
    permLift (𝐅 (((da.insertCup 𝐊 n X).front 𝐊).drop (n + X.length))) l =
      𝐅 X * permLift (𝐅 ((da.front 𝐊).drop n)) l := by
  have hh : 𝐅 (dualStr 𝐊 X) * 𝐅 X = 1 := by
    rw [dualStr_eq, ← wordPerm_append, ← List.map_append]
    exact wordPerm_append_dualWord_one hσ X
  have hdrop : ((da.insertCup 𝐊 n X).front 𝐊).drop (n + X.length) =
      dualStr 𝐊 X ++ (da.front 𝐊).drop n := by
    rw [Disc.front_insertCup da n X hp, List.append_assoc, List.drop_append, List.length_take,
      Nat.min_eq_left hn, List.drop_eq_nil_of_le (by simp), List.nil_append, Nat.add_sub_cancel_left,
      List.append_assoc, List.drop_left]
  simp only [hdrop, List.map_append, wordPerm_append, permLift, mul_inv_rev, mul_assoc, inv_eq_of_mul_eq_one_right hh]

private theorem placedCup_lift (h : PieceHyps Cat ws dimE)
    (code : RT.Perms ↪ Fin d) {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {da F : Disc Letter 𝐀} {n : ℕ} {X : Word} {k : List Step × ℕ × LetterPart}
    {Ea E' : List LetterEntry} {σ : ℕ → ℕ}
    (hv : da.Valid 𝐊) (hd : PartsDen Cat ws (da.term 𝐊))
    (hp : da.Placeable 𝐊 n) (hn : n ≤ (da.front 𝐊).length)
    (hk : k.1 = [] ∧ isDiscL k.2.2 = false ∧ ∀ m, splitAtL m k.2.2 = none)
    (hi : DiscInsE 𝐊 isDiscL splitAtL cutAtL (da.insertCup 𝐊 n X)
      (insEL 𝐊 isDiscL splitAtL cutAtL da n X k Ea) F E' σ)
    (hdF : PartsDen Cat ws (F.term 𝐊)) :
    Cat.Listed X ∧ ∃ e' ∈ E', e'.2.2.2 = k.2 ∧
      (F.term 𝐊).sub (e'.1 ++ e'.2.2.1) = some (.atom ((𝐊).cup X)) ∧
      ∀ l, tLift 𝐨 (F.term 𝐊) (e'.1 ++ e'.2.2.1) l =
        permLift (𝐅 ((da.front 𝐊).drop n)) l := by
  have hm : (da.insNew 𝐊 n X, X, k) ∈ insEL 𝐊 isDiscL splitAtL cutAtL da n X k Ea := List.mem_cons_self
  have ha : ((da.insertCup 𝐊 n X).term 𝐊).sub (da.insNew 𝐊 n X ++ k.1) = some (.atom ((𝐊).cup X)) := by
    rw [hk.1, List.append_nil]
    exact Disc.insNew_sub da n X
  obtain ⟨e', he', hk', ha', hl⟩ := discInsE_lift
    (K := 𝐊) (out := 𝐨) (okA := fun a => a.kind = .bend → Cat.Listed a.tgt)
    (okW := fun Y => Cat.Listed (Y ++ WordNode.dualWord Y))
    (ins_id_empty Cat ws T).2 (fun Y => (ins_cup_plain Cat ws T hσ Y).2.1)
    (fun f g => outPC_tensor _ _)
    (fun b i Y hY hb => (InsAgree.bodyInsert (code := code) Cat ws hact hone hσ
      (show Cat.Listed Y from fun a hy => hY a (List.mem_append_left _ hy)) b i hb).output.symm)
    (fun L i Y hY => out_id_insert Cat ws T hσ L Y i hY) (fun Y hY => hY rfl)
    hi hm hk.2.1 hk.2.2 ha (fun c hc _ => (hdF.1 c hc).2.2)
  have hc := Term.parts_of_sub _ _ _ ha' ((𝐊).cup X) List.mem_cons_self
  have hX : Cat.Listed X := fun a hy => (hdF.1 _ hc).2.2 a (List.mem_append_left _ hy)
  refine ⟨hX, e', he', hk', ha', fun l => ?_⟩
  rw [hl l]
  change tLift 𝐨 _ (da.insNew 𝐊 n X ++ k.1) l = _
  rw [hk.1, List.append_nil]
  exact insNew_tLift_at h hσ da n X l hv hd hp hn hX

/-- The entry of any block cup in the final disc, with its lift computed from the preceding blocks
and the old suffix. The block's letters are listed by denotation in the final disc. -/
theorem Record.placedCups_lift (h : PieceHyps Cat ws dimE)
    (code : RT.Perms ↪ Fin d) {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {da F : Disc Letter 𝐀} {n : ℕ} {Xs : List Word}
    {kf : ℕ → List Step × ℕ × LetterPart} {Ea E E' : List LetterEntry} {σ : ℕ → ℕ}
    (hv : da.Valid 𝐊) (hd : PartsDen Cat ws (da.term 𝐊))
    (hp : da.Placeable 𝐊 n) (hn : n ≤ (da.front 𝐊).length)
    (hX : ∀ Y ∈ Xs, ∀ w ∈ Y, ¬ (𝐊).colour w)
    (hkf : ∀ j, (kf j).1 = [] ∧ isDiscL (kf j).2.2 = false ∧ ∀ m, splitAtL m (kf j).2.2 = none)
    (hsub : ∀ e ∈ insCupsEL 𝐊 isDiscL splitAtL cutAtL da n Xs kf Ea, e ∈ E)
    (hi : DiscInsE 𝐊 isDiscL splitAtL cutAtL (da.insertCups 𝐊 n Xs) E F E' σ)
    (hdF : PartsDen Cat ws (F.term 𝐊)) :
    ∀ j < Xs.length, Cat.Listed (Xs.getD j []) ∧ ∃ e' ∈ E', e'.2.2.2 = (kf j).2 ∧
      (F.term 𝐊).sub (e'.1 ++ e'.2.2.1) = some (.atom ((𝐊).cup (Xs.getD j []))) ∧
      ∀ l, tLift 𝐨 (F.term 𝐊) (e'.1 ++ e'.2.2.1) l =
        𝐅 (Xs.take j).flatten * permLift (𝐅 ((da.front 𝐊).drop n)) l := by
  induction Xs generalizing da n kf Ea with
  | nil => simp
  | cons X Xs ih =>
    obtain ⟨hp', hn'⟩ := Disc.placeable_mid da n X hv hn hp
    have hv' := Disc.valid_insertCup da n X (hX X List.mem_cons_self) hv hp
    have hX' : ∀ Y ∈ Xs, ∀ w ∈ Y, ¬ (𝐊).colour w := fun Y hY => hX Y (List.mem_cons_of_mem _ hY)
    simp only [Disc.insertCups, insCupsEL] at hsub hi
    obtain ⟨E0, hi0, hsub0⟩ := DiscInsE.sub hsub hi
    have hi1 := DiscInsE.insCupsShift (K := 𝐊) (isDisc := isDiscL) (splitAt := splitAtL) (cutAt := cutAtL)
      Xs (fun j => kf (j + 1)) (.refl _ (insEL 𝐊 isDiscL splitAtL cutAtL da n X (kf 0) Ea))
      hv' hp' hn' hX'
    obtain ⟨hl, e₀, he₀, hk₀, ha₀, hl₀⟩ := placedCup_lift h code hact hone hσ hv hd hp hn
      (hkf 0) (hi1.trans hi0) hdF
    intro j hj
    cases j with
    | zero =>
      refine ⟨hl, e₀, hsub0 _ he₀, hk₀, ha₀, fun l => ?_⟩
      simpa using hl₀ l
    | succ j =>
      have hd' := (insertCup_typed_den h hv hd hp hl).2
      obtain ⟨hl', e', he', hk', ha', hr⟩ := ih hv' hd' hp' hn' hX' (fun j => hkf (j + 1))
        hsub hi j (by simpa using hj)
      refine ⟨hl', e', he', hk', ha', fun l => ?_⟩
      rw [hr l, insCup_mid_lift hσ hp hn X l]
      simp only [List.take_succ_cons, List.flatten_cons, List.map_append, wordPerm_append, mul_assoc]

end SymPlGH.Paper.Section14Record
