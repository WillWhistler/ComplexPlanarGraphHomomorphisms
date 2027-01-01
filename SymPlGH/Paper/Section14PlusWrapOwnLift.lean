module

public import SymPlGH.Paper.Section14PlusWrapOwnRows
public import SymPlGH.Paper.Section14PlusDiscFamilyEntInsBlocks

/-! Transporting right lifts with the rows of the cups of a band. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat ws a))

/-- A predicate of a cup leaf, a starting offset in that cup, and the right lift
of the corresponding cup in the written out term. -/
def BandRowLift (Cat : PlusCatalogue P) (ws : WordProgram) (T : LiftedLetters RT P.R.letters H)
    (F : ℕ → ℕ → H → Prop) (t : Term Letter 𝐀) (cs : List CupRow) (l : H) : Prop :=
  ∀ c ∈ cs, F c.2.2.1 (bandSt c) (tLift 𝐨 t c.1 l)

theorem bandRow_insT_lift
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {da : Disc Letter 𝐀} (hd : PartsDen Cat ws (da.term 𝐊))
    {X : Word} (hX : Cat.Listed X ∧ Cat.Listed (WordNode.dualWord X))
    {Q : List Step} {S : Word} (hQ : BCup da Q S) (n : ℕ) (l : H) :
    tLift 𝐨 ((da.insertCup 𝐊 n X).term 𝐊) (da.insT 𝐊 n X Q) l = tLift 𝐨 (da.term 𝐊) Q l := by
  classical
  let code := (Fintype.equivFin RT.Perms).toEmbedding
  exact Disc.insT_tLift (K := 𝐊) (out := 𝐨)
    (okA := fun a => a.kind = .bend → Cat.Listed a.tgt)
    (okW := fun Y => Cat.Listed (Y ++ WordNode.dualWord Y))
    (ins_id_empty Cat ws T).2 (fun Y => (ins_cup_plain Cat ws T hσ Y).2.1)
    (fun f g => outPC_tensor _ _)
    (fun b i Y hY hb => (InsAgree.bodyInsert (code := code) (act := fun _ a => a)
      Cat ws (fun _ => rfl) (fun _ => rfl) hσ
      (show Cat.Listed Y from fun a hy => hY a (List.mem_append_left _ hy)) b i hb).output.symm)
    (fun L i Y hY => out_id_insert Cat ws T hσ L Y i hY)
    da n X Q ((𝐊).cup S) l (fun a ha => (List.mem_append.mp ha).elim (hX.1 a) (hX.2 a))
    (fun a ha _ => (hd.1 a ha).2.2) hQ.sub

theorem BandRowLift.insCups (h : PieceHyps Cat ws dimE)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {F : ℕ → ℕ → H → Prop} {da : Disc Letter 𝐀} {n : ℕ} {Xs : List Word} {cs : List CupRow}
    {kf : ℕ → ℕ × ℕ} {l : H}
    (hv : da.Valid 𝐊) (hd : PartsDen Cat ws (da.term 𝐊))
    (hp : da.Placeable 𝐊 n) (hn : n ≤ (da.front 𝐊).length)
    (hX : ∀ Y ∈ Xs, ∀ w ∈ Y, ¬ (𝐊).colour w)
    (hl : ∀ Y ∈ Xs, Cat.Listed Y ∧ Cat.Listed (WordNode.dualWord Y))
    (hcs : ∀ c ∈ cs, ∃ S, BCup da c.1 S)
    (hold : BandRowLift Cat ws T F (da.term 𝐊) cs l)
    (hnew : ∀ j < Xs.length, F (kf j).1 (kf j).2
      (𝐅 (Xs.take j).flatten * permLift (𝐅 ((da.front 𝐊).drop n)) l)) :
    BandRowLift Cat ws T F ((da.insertCups 𝐊 n Xs).term 𝐊) (bandInsR 𝐊 da n Xs kf cs) l := by
  induction Xs generalizing da n kf cs with
  | nil => simpa only [Disc.insertCups, bandInsR] using hold
  | cons X Xs ih =>
    obtain ⟨hp', hn'⟩ := Disc.placeable_mid da n X hv hn hp
    have hv' := Disc.valid_insertCup da n X (hX X List.mem_cons_self) hv hp
    have hL := hl X List.mem_cons_self
    have hd' := (insertCup_typed_den h hv hd hp hL.1).2
    rw [Disc.insertCups, bandInsR]
    refine ih hv' hd' hp' hn' (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))
      (fun Y hY => hl Y (List.mem_cons_of_mem _ hY)) ?_ ?_ ?_
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨X, BCup.insertCup_new da n X⟩
      · obtain ⟨c₀,hc₀,rfl⟩ := List.mem_map.mp hc
        obtain ⟨S,hS⟩ := hcs c₀ hc₀
        exact ⟨S,(hS.insertCup n X).1⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · change F (kf 0).1 (kf 0).2 (tLift 𝐨 _ (da.insNew 𝐊 n X) l)
        rw [insNew_tLift_at h hσ da n X l hv hd hp hn hL.1]
        simpa using hnew 0 (by simp)
      · obtain ⟨c₀,hc₀,rfl⟩ := List.mem_map.mp hc
        obtain ⟨S,hS⟩ := hcs c₀ hc₀
        rw [bandRow_insT_lift hσ hd hL hS n l]
        exact hold c₀ hc₀
    · intro j hj
      rw [insCup_mid_lift hσ hp hn X l]
      simpa only [List.take_succ_cons, List.flatten_cons, List.map_append, wordPerm_append, mul_assoc]
        using hnew (j + 1) (by simpa using hj)

/-- Reading the duals of the preceding letters from the right is the forward
permutation of this prefix, even for a zero length prefix. -/
theorem bandRow_cupDrop
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (U V : Word) (l : H) :
    leftLift T.σ ((((U ++ V) ++ WordNode.dualWord (U ++ V)).map P.X.letterOf).drop
      (2 * (U ++ V).length - U.length)) l = 𝐅 U * l := by
  have he : WordNode.dualWord (U ++ V) = WordNode.dualWord V ++ WordNode.dualWord U := by
    simp [WordNode.dualWord]
  have hs : 2 * (U ++ V).length - U.length =
      (((U ++ V) ++ WordNode.dualWord V).map P.X.letterOf).length := by
    simp only [List.length_map, List.length_append, length_dualWord]
    omega
  have hperm : 𝐅 (WordNode.dualWord U) * 𝐅 U = 1 := by
    rw [← wordPerm_append, ← List.map_append]
    exact wordPerm_append_dualWord_one hσ U
  have hx : (((U ++ V) ++ WordNode.dualWord (U ++ V)).map P.X.letterOf) =
      (((U ++ V) ++ WordNode.dualWord V).map P.X.letterOf) ++
        ((WordNode.dualWord U).map P.X.letterOf) := by
    rw [he, ← List.append_assoc, List.map_append]
  rw [hs, hx, List.drop_left, leftLift,
    inv_eq_of_mul_eq_one_right hperm]

/-- Inserting the blocks of one cup reads each row at the lift prescribed by
the corresponding offset in the original cup. -/
theorem BandRowLift.place (h : PieceHyps Cat ws dimE)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {F : ℕ → ℕ → H → Prop} {da : Disc Letter 𝐀} {n : ℕ} {Xs : List Word} {cs : List CupRow}
    {o : ℕ} {l : H} {w : Word}
    (hv : da.Valid 𝐊) (hd : PartsDen Cat ws (da.term 𝐊))
    (hp : da.Placeable 𝐊 n) (hn : n ≤ (da.front 𝐊).length)
    (hX : ∀ Y ∈ Xs, ∀ a ∈ Y, ¬ (𝐊).colour a)
    (hl : ∀ Y ∈ Xs, Cat.Listed Y ∧ Cat.Listed (WordNode.dualWord Y))
    (hcs : ∀ c ∈ cs, ∃ S, BCup da c.1 S)
    (hold : BandRowLift Cat ws T F (da.term 𝐊) cs l)
    (hw : w = Xs.flatten)
    (hnew : ∀ st ≤ w.length, F o st
      (leftLift T.σ (((w ++ WordNode.dualWord w).map P.X.letterOf).drop (2 * w.length - st))
        (permLift (𝐅 ((da.front 𝐊).drop n)) l))) :
    BandRowLift Cat ws T F ((da.insertCups 𝐊 n Xs).term 𝐊) (bandInsR 𝐊 da n Xs (placeKf o Xs) cs) l := by
  refine BandRowLift.insCups h hσ hv hd hp hn hX hl hcs hold ?_
  intro j _
  have he : w = (Xs.take j).flatten ++ (Xs.drop j).flatten := by
    rw [← List.flatten_append, List.take_append_drop, hw]
  rw [he] at hnew
  have hj := hnew (Xs.take j).flatten.length (by rw [List.length_append]; omega)
  rw [bandRow_cupDrop hσ] at hj
  rw [List.length_flatten] at hj
  exact hj

end SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Record
