module

public import SymPlGH.Even.Direct.OrbitKeysSurgery
public import SymPlGH.Even.Direct.BandMarkOneProgram
public import SymPlGH.Even.Direct.EndBandsProgram
public import SymPlGH.Even.Direct.CircleCutsProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-!
# The band system of the doubled ends cut at letters, as a program

Lemma 14.34 (the interval calculation on the doubled ends).

With no letter set apart, the number of a state of the letter kind at an end of a letter of a recipe is read off the
context of the recipe: twice the number `N` of letters, plus `N` at the end `true`, plus the number of letters before
the letter (`stateCoord_noRail`, `cutCoordProgram`). A coordinate marked keeping the other marks and a letter cut are programs
(`markKeepProgram`, `cutLetterProgram`). A cut adds at most sixteen bands and makes no band longer (`cutLetter_bandsLE`), and a
well-formed system is quadratic in the number of its bands and the bit length of its longest band (`sysB_size_le`).
Every system of the fold of the cuts is the system cut at a prefix of the cuts, well formed by `cutSys_spec`; so the
fold of the cuts stays below a cap quadratic in its input (`cutFold_bound`), and the band system of the doubled ends of
a recipe cut at a list of its letters is a program (`ownerCutSysProgram`, `ownerCutSysProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner SymPlGH.Record.Direct
  SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB LNB WPB sysB bandB nSysB LB cutsB isolateProgram isolateProgram_run
  markBandProgram markBandProgram_run crossTwoProgram crossTwoProgram_run lt_two_pow_of_size size_le_of_lt_two_pow
  sysB_size bandB_size listBitEncoding_size_perm)
open SymPlGH.Record.Direct.JoinProg (PieceB jCtxB endBandsProgram endBandsProgram_run jctxProgram jctxProgram_run
  cNret cNret_run cRbProgram cRbProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run boundedFold boundedFold_run)

/-! ## The numbers of the states with no letter set apart -/

/-- **The number of a state of the doubled ends with no letter set apart, from the context of the recipe**: twice the
number of letters for the kind `true`, the number of letters for the end `true`, plus the number of letters before the
letter. -/
theorem stateCoord_noRail {W : WordProgram} {R : SymPlGH.Record.Direct.Expr} {c : ℕ × ℕ}
    (hc : c ∈ Expr.positions W R) (b u : Bool) :
    Expr.stateCoord W noRail R ((c, b), u) = (if u then 2 * (ctxOf noRail W R).nret else 0) +
      ((if b then (ctxOf noRail W R).nret else 0) + (ctxOf noRail W R).rb c.1 c.2) := by
  obtain ⟨w, hw, hcw⟩ := List.mem_flatMap.mp hc
  obtain ⟨hcw1, hcw2⟩ := (Expr.mem_posWord W).mp hcw
  have hrail : ∀ a, noRail (dualLetter a) = noRail a := fun _ => rfl
  have hidx : (Expr.retained W noRail R).idxOf c = Expr.retBefore W noRail R c.1 c.2 :=
    Expr.idxOf_retained (by rw [hcw1]; exact hw) (by rw [hcw1]; exact hcw2) rfl
  unfold Expr.stateCoord Expr.endCoord
  dsimp only
  rw [ctx_nret R hrail, ctx_rb R hrail, ← hidx]

/-! ## The programs of a cut -/

section Coord

variable {I : Type} {eI : BitEncoding I} (c : Program I JCtx eI jCtxB) (x : Program I (ℕ × ℕ) eI LB)

/-- **The number of the state of the letter kind at an end of a letter, from the context of the recipe**, with no
letter set apart: `2N` at the end `false` and `3N` at the end `true`, plus the number of letters before the letter. -/
def cutCoordProgram (b : Bool) : Program I ℕ eI NB :=
  addP (natMulProgram (natProgram (if b then 3 else 2)) (cNret c))
    (cRbProgram c ((projectFirst NB NB).comp x) ((projectSecond NB NB).comp x))

/-- Running the program `cutCoordProgram c x b` on `i` returns `(if b then 3 else 2) * (c.run i).nret +
(c.run i).rb (x.run i).1 (x.run i).2`. -/
@[simp] theorem cutCoordProgram_run (b : Bool) (i : I) :
    (cutCoordProgram c x b).run i = (if b then 3 else 2) * (c.run i).nret + (c.run i).rb (x.run i).1 (x.run i).2 := by
  simp [cutCoordProgram]

end Coord

/-- **A coordinate marked, the other marks kept, as a program**, input `(c, S)` (`markKeep`). -/
def markKeepProgram : Program (ℕ × System Bool) (System Bool) nSysB sysB :=
  markBandProgram.comp (((projectSecond sysB NB).comp isolateProgram).fanout
    ((projectFirst sysB NB).comp isolateProgram))

/-- Running the program `markKeepProgram` on `(c, S)` returns `markKeep S c`. -/
@[simp] theorem markKeepProgram_run (c : ℕ) (S : System Bool) : markKeepProgram.run (c, S) = markKeep S c := by
  simp only [markKeepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, isolateProgram_run,
    markBandProgram_run]
  rfl

/-- **A letter cut, as a program**, input `(S, (c₁, c₂))` (`cutLetter`): the two coordinates crossed, then each
marked. -/
def cutLetterProgram : Program (System Bool × (ℕ × ℕ)) (System Bool) (prodBitEncoding sysB LB) sysB :=
  let I := prodBitEncoding sysB LB
  let S : Program _ (System Bool) I sysB := projectFirst _ _
  let p : Program _ (ℕ × ℕ) I LB := projectSecond _ _
  let c₁ : Program _ ℕ I NB := (projectFirst NB NB).comp p
  let c₂ : Program _ ℕ I NB := (projectSecond NB NB).comp p
  let X : Program _ (System Bool) I sysB := crossTwoProgram.comp (p.fanout S)
  markKeepProgram.comp (c₂.fanout (markKeepProgram.comp (c₁.fanout X)))

/-- Running the program `cutLetterProgram` on `(S, (c₁, c₂))` returns `cutLetter S c₁ c₂`. -/
@[simp] theorem cutLetterProgram_run (S : System Bool) (c₁ c₂ : ℕ) : cutLetterProgram.run (S, (c₁, c₂)) = cutLetter S c₁ c₂ := by
  simp only [cutLetterProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    crossTwoProgram_run, markKeepProgram_run]
  rfl

/-- The step of the fold of the cuts. -/
theorem cutLetterProgram_step :
    (fun s x => cutLetterProgram.run (s, x)) = fun (s : System Bool) (p : ℕ × ℕ) => cutLetter s p.1 p.2 := by
  funext s p
  obtain ⟨c₁, c₂⟩ := p
  exact cutLetterProgram_run s c₁ c₂

/-! ## The bands of the cuts -/

/-- **The bands of a system have length at most `V`.** -/
def BandsLE (V : ℕ) (S : System Bool) : Prop := ∀ b ∈ S.bands, b.1 ≤ V

/-- The length of every name is at most `V` when the bands are. -/
theorem lenOf_le_of_bandsLE {V : ℕ} {S : System Bool} (h : BandsLE V S) (i : ℕ) : S.lenOf i ≤ V := by
  unfold System.lenOf
  cases hb : S.bands[i]? with
  | none => simp
  | some b =>
      simp only [Option.map_some, Option.getD_some]
      exact h b (List.mem_of_getElem? hb)

/-- The bands after a split: the two parts appended. -/
theorem bands_splitBand (S : System Bool) (i t : ℕ) :
    (S.splitBand i t).bands = S.bands ++ [(t, S.revOf i, S.markOf i), (S.lenOf i - t, S.revOf i, S.markOf i)] := rfl

/-- Setting marks replaces the marks of the bands satisfying `P`. -/
theorem bands_setMarks (S : System Bool) (P : ℕ → Bool) (b : Bool) :
    (S.setMarks P b).bands = S.bands.mapIdx fun k bd => (bd.1, bd.2.1, if P k then b else bd.2.2) := rfl

/-- Swapping images keeps the bands. -/
theorem bands_swapImg (S : System Bool) (a b : ℕ) : (S.swapImg a b).bands = S.bands := rfl

/-- Crossing two coordinates gives the bands of the two isolations. -/
theorem bands_crossTwo (S : System Bool) (c₁ c₂ : ℕ) :
    (S.crossTwo c₁ c₂).bands = ((S.isolate c₁).1.isolate c₂).1.bands := by
  unfold System.crossTwo
  exact bands_swapImg _ _ _

/-- **A split adds two bands**, of lengths at most `V` when the offset is. -/
theorem splitBand_bandsLE {V : ℕ} {S : System Bool} (h : BandsLE V S) (i : ℕ) {t : ℕ} (ht : t ≤ V) :
    BandsLE V (S.splitBand i t) ∧ (S.splitBand i t).bands.length = S.bands.length + 2 := by
  have hi := lenOf_le_of_bandsLE h i
  unfold BandsLE
  rw [bands_splitBand]
  refine ⟨fun b hb => ?_, by simp⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | rfl | rfl
  · exact h b hb
  · exact ht
  · exact le_trans (Nat.sub_le _ _) hi

/-- The offset of a located coordinate lies in its band. -/
theorem locate_snd_le (S : System Bool) (x : ℕ) : (S.locate x).2 ≤ S.lenOf (S.locate x).1 := by
  unfold System.locate
  cases h : S.coverList x with
  | nil => simp
  | cons e l =>
      have he : e ∈ S.coverList x := by rw [h]; exact List.mem_cons_self
      obtain ⟨j, -, he⟩ := List.mem_flatMap.mp he
      split_ifs at he with hc
      · rw [List.mem_singleton] at he
        subst he
        simp only [List.getD_cons_zero]
        omega
      · exact absurd he List.not_mem_nil

/-- **An isolation adds at most four bands and makes no band longer.** -/
theorem isolate_bandsLE {V : ℕ} {S : System Bool} (h : BandsLE V S) (x : ℕ) :
    BandsLE V (S.isolate x).1 ∧ (S.isolate x).1.bands.length ≤ S.bands.length + 4 := by
  have ht := locate_snd_le S x
  have hi := lenOf_le_of_bandsLE h (S.locate x).1
  have step2 : ∀ (S1 : System Bool) (j : ℕ), BandsLE V S1 →
      BandsLE V (if 1 < S1.lenOf j then S1.splitBand j 1 else S1) ∧
        (if 1 < S1.lenOf j then S1.splitBand j 1 else S1).bands.length ≤ S1.bands.length + 2 := by
    intro S1 j h1
    split_ifs with hj
    · have := splitBand_bandsLE h1 j (show 1 ≤ V from le_trans hj.le (lenOf_le_of_bandsLE h1 j))
      exact ⟨this.1, by omega⟩
    · exact ⟨h1, by omega⟩
  have step1 : BandsLE V (if 0 < (S.locate x).2 then S.splitBand (S.locate x).1 (S.locate x).2 else S) ∧
      (if 0 < (S.locate x).2 then S.splitBand (S.locate x).1 (S.locate x).2 else S).bands.length ≤
        S.bands.length + 2 := by
    split_ifs
    · have := splitBand_bandsLE h (S.locate x).1 (le_trans ht hi)
      exact ⟨this.1, by omega⟩
    · exact ⟨h, by omega⟩
  obtain ⟨a1, a2⟩ := step2 _ (if 0 < (S.locate x).2 then S.bands.length + 1 else (S.locate x).1) step1.1
  have hl := step1.2
  unfold System.isolate
  dsimp only
  exact ⟨a1, by omega⟩

/-- Setting marks keeps the bands and their lengths. -/
theorem setMarks_bandsLE {V : ℕ} {S : System Bool} (h : BandsLE V S) (P : ℕ → Bool) (b : Bool) :
    BandsLE V (S.setMarks P b) ∧ (S.setMarks P b).bands.length = S.bands.length := by
  unfold BandsLE
  rw [bands_setMarks]
  refine ⟨fun bd hbd => ?_, by simp⟩
  rw [List.mem_mapIdx] at hbd
  obtain ⟨k, hk, rfl⟩ := hbd
  exact h S.bands[k] (List.getElem_mem hk)

/-- Crossing two coordinates adds at most eight bands and makes no band longer. -/
theorem crossTwo_bandsLE {V : ℕ} {S : System Bool} (h : BandsLE V S) (c₁ c₂ : ℕ) :
    BandsLE V (S.crossTwo c₁ c₂) ∧ (S.crossTwo c₁ c₂).bands.length ≤ S.bands.length + 8 := by
  obtain ⟨a1, a2⟩ := isolate_bandsLE h c₁
  obtain ⟨b1, b2⟩ := isolate_bandsLE a1 c₂
  unfold BandsLE at b1 ⊢
  rw [bands_crossTwo]
  exact ⟨b1, by omega⟩

/-- Marking a coordinate adds at most four bands and makes no band longer. -/
theorem markKeep_bandsLE {V : ℕ} {S : System Bool} (h : BandsLE V S) (c : ℕ) :
    BandsLE V (markKeep S c) ∧ (markKeep S c).bands.length ≤ S.bands.length + 4 := by
  obtain ⟨a1, a2⟩ := isolate_bandsLE h c
  obtain ⟨b1, b2⟩ := setMarks_bandsLE a1 (fun k => decide (k = (S.isolate c).2)) true
  unfold markKeep
  exact ⟨b1, by omega⟩

/-- **A cut adds at most sixteen bands and makes no band longer.** -/
theorem cutLetter_bandsLE {V : ℕ} {S : System Bool} (h : BandsLE V S) (c₁ c₂ : ℕ) :
    BandsLE V (cutLetter S c₁ c₂) ∧ (cutLetter S c₁ c₂).bands.length ≤ S.bands.length + 16 := by
  obtain ⟨a1, a2⟩ := crossTwo_bandsLE h c₁ c₂
  obtain ⟨b1, b2⟩ := markKeep_bandsLE a1 c₁
  obtain ⟨d1, d2⟩ := markKeep_bandsLE b1 c₂
  unfold cutLetter
  exact ⟨d1, by omega⟩

/-- **Cuts at `k` pairs add at most `16 k` bands and make no band longer**, from any system. -/
theorem foldl_cutLetter_bandsLE {V : ℕ} : ∀ (ps : List (ℕ × ℕ)) (S : System Bool), BandsLE V S →
    BandsLE V (ps.foldl (fun S p => cutLetter S p.1 p.2) S) ∧
      (ps.foldl (fun S p => cutLetter S p.1 p.2) S).bands.length ≤ S.bands.length + 16 * ps.length
  | [], S, h => ⟨h, by simp⟩
  | p :: ps, S, h => by
      obtain ⟨a1, a2⟩ := cutLetter_bandsLE h p.1 p.2
      obtain ⟨b1, b2⟩ := foldl_cutLetter_bandsLE ps _ a1
      rw [List.foldl_cons, List.length_cons]
      exact ⟨b1, by omega⟩

/-! ## The size of a well-formed system -/

/-- **A well-formed system with at most `A` bands, each of length at most `V`, has at most
`4 (A (2 s + 6) + 1) + 6 (A (a + 1) + 1) + 2` bits**, `s` and `a` the bit lengths of `V` and `A`. -/
theorem sysB_size_le {S : System Bool} (hS : S.WF) {A V : ℕ} (hA : S.bands.length ≤ A) (hV : BandsLE V S) :
    sysB.size S ≤ 4 * (A * (2 * natBitEncoding.size V + 6) + 1) + 6 * (A * (natBitEncoding.size A + 1) + 1) + 2 := by
  have hb : (listBitEncoding bandB).size S.bands ≤
      2 * (S.bands.length * (2 * natBitEncoding.size V + 5 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun b hb => by
      rw [bandB_size]
      have := natBitEncoding_size_mono (hV b hb)
      omega
  have hlt : ∀ i ∈ S.src, i < S.bands.length := fun i hi => System.lt_of_mem_src hS hi
  have hsl : S.src.length ≤ S.bands.length := by
    have hsub : S.src.Subperm (List.range S.bands.length) :=
      hS.nodup.subperm fun i hi => List.mem_range.mpr (hlt i hi)
    simpa using hsub.length_le
  have hs : LNB.size S.src ≤ 2 * (S.src.length * (natBitEncoding.size A + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun i hi => natBitEncoding_size_mono (by have := hlt i hi; omega)
  have hi : LNB.size S.img = LNB.size S.src := listBitEncoding_size_perm NB hS.perm
  have h1 : S.bands.length * (2 * natBitEncoding.size V + 5 + 1) ≤ A * (2 * natBitEncoding.size V + 6) :=
    Nat.mul_le_mul hA (by omega)
  have h2 : S.src.length * (natBitEncoding.size A + 1) ≤ A * (natBitEncoding.size A + 1) :=
    Nat.mul_le_mul (by omega) le_rfl
  rw [sysB_size]
  omega

/-- The bands of a system are shorter than two to its size. -/
theorem bandsLE_two_pow (S : System Bool) : BandsLE (2 ^ sysB.size S) S := fun b hb => by
  have h1 : bandB.size b ≤ (listBitEncoding bandB).size S.bands := elementSize_le_listBitEncodingSize bandB hb
  have h2 := bandB_size b
  have h3 := sysB_size S
  exact le_of_lt (lt_two_pow_of_size (by omega))

/-! ## The fold of the cuts -/

/-- The numbers of the two states of the letter kind of a letter, with no letter set apart. -/
def cutPair (W : WordProgram) (R : SymPlGH.Record.Direct.Expr) (c : ℕ × ℕ) : ℕ × ℕ :=
  (Expr.stateCoord W noRail R ((c, false), true), Expr.stateCoord W noRail R ((c, true), true))

section Fold

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- The cut system is the fold of the cuts over the pairs of numbers of the cuts. -/
theorem cutSys_eq_foldl (TP : TablePieces listOne tsrc) (W : WordProgram) (R : SymPlGH.Record.Direct.Expr)
    (cuts : List (ℕ × ℕ)) :
    cutSys W TP R cuts =
      (cuts.map (cutPair W R)).foldl (fun S p => cutLetter S p.1 p.2) (Expr.endBands W noRail TP R) := by
  rw [List.foldl_map]
  rfl

/-- The cap constant of the fold of the cuts. -/
def ownerCutConstant : ℕ := 2000

/-- The quadratic bound of the cap. -/
theorem ownerCut_poly (n : ℕ) :
    4 * (17 * n * (2 * n + 6) + 1) + 6 * (17 * n * (17 * n + 1) + 1) + 2 ≤ 2000 * (n + 1) ^ 2 := by
  nlinarith

/-- **A well-formed state of the fold of cuts at a prefix `ps` of the entries fits the cap**: it has at most sixteen
bands more than the start for every cut, none longer than two to the size of the start. -/
theorem foldState_size_le (S0 : System Bool) (ps rest : List (ℕ × ℕ))
    (hWF : (ps.foldl (fun s p => cutLetter s p.1 p.2) S0).WF) :
    sysB.size (ps.foldl (fun s p => cutLetter s p.1 p.2) S0) ≤
      ownerCutConstant * ((prodBitEncoding sysB (listBitEncoding LB)).size (S0, ps ++ rest) + 1) ^ 2 := by
  obtain ⟨hV, hA⟩ := foldl_cutLetter_bandsLE ps S0 (bandsLE_two_pow S0)
  have hsz := sysB_size_le hWF hA hV
  have hin : (prodBitEncoding sysB (listBitEncoding LB)).size (S0, ps ++ rest) =
      2 * sysB.size S0 + 1 + (listBitEncoding LB).size (ps ++ rest) := prodBitEncoding_size _ _ _
  have hb0 : S0.bands.length ≤ sysB.size S0 := by
    have h1 := length_le_listBitEncodingSize bandB S0.bands
    have h2 := sysB_size S0
    omega
  have hk : ps.length ≤ (listBitEncoding LB).size (ps ++ rest) := by
    have h1 := length_le_listBitEncodingSize LB (ps ++ rest)
    rw [List.length_append] at h1
    omega
  generalize (prodBitEncoding sysB (listBitEncoding LB)).size (S0, ps ++ rest) = n at hin ⊢
  have hA' : S0.bands.length + 16 * ps.length ≤ 17 * n := by omega
  have hsV : natBitEncoding.size (2 ^ sysB.size S0) ≤ n :=
    (size_le_of_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))).trans (by omega)
  have hsA : natBitEncoding.size (S0.bands.length + 16 * ps.length) ≤ 17 * n :=
    (size_le_of_lt_two_pow Nat.lt_two_pow_self).trans hA'
  have m1 : (S0.bands.length + 16 * ps.length) * (2 * natBitEncoding.size (2 ^ sysB.size S0) + 6) ≤
      17 * n * (2 * n + 6) := Nat.mul_le_mul hA' (by omega)
  have m2 : (S0.bands.length + 16 * ps.length) * (natBitEncoding.size (S0.bands.length + 16 * ps.length) + 1) ≤
      17 * n * (17 * n + 1) := Nat.mul_le_mul hA' (by omega)
  have hp := ownerCut_poly n
  have hc : ownerCutConstant * (n + 1) ^ 2 = 2000 * (n + 1) ^ 2 := rfl
  omega

/-- **Every state of the fold of the cuts fits the cap**: it is the system cut at a prefix of the cuts, well formed by
`cutSys_spec`. -/
theorem cutFold_bound (TP : TablePieces listOne tsrc) {W : WordProgram} {R : SymPlGH.Record.Direct.Expr}
    {cuts : List (ℕ × ℕ)} (hR : R.CircleTyped W listOne tsrc) (hnd : cuts.Nodup)
    (hpos : ∀ c ∈ cuts, c ∈ Expr.positions W R) (consumed remaining : List (ℕ × ℕ))
    (hsplit : cuts.map (cutPair W R) = consumed ++ remaining) :
    sysB.size (TM2ThreadedListFold.stateAfter cutLetterProgram.run (Expr.endBands W noRail TP R) consumed) ≤
      ownerCutConstant * ((prodBitEncoding sysB (listBitEncoding LB)).size
        (Expr.endBands W noRail TP R, cuts.map (cutPair W R)) + 1) ^ 2 := by
  have hst : TM2ThreadedListFold.stateAfter cutLetterProgram.run (Expr.endBands W noRail TP R) consumed =
      consumed.foldl (fun s p => cutLetter s p.1 p.2) (Expr.endBands W noRail TP R) :=
    congrArg (fun f => List.foldl f (Expr.endBands W noRail TP R) consumed) cutLetterProgram_step
  have hcons : consumed = (cuts.take consumed.length).map (cutPair W R) := by
    rw [List.map_take, hsplit, List.take_left]
  have hWF : (consumed.foldl (fun s p => cutLetter s p.1 p.2) (Expr.endBands W noRail TP R)).WF := by
    have h := (cutSys_spec TP hR (cuts.take consumed.length) (hnd.sublist (List.take_sublist _ _))
      fun c hc => hpos c (List.mem_of_mem_take hc)).1
    rwa [cutSys_eq_foldl, ← hcons] at h
  rw [hst, hsplit]
  exact foldState_size_le _ consumed remaining hWF

end Fold

/-! ## The program -/

/-- The rails of the doubled ends with no letter set apart, as a program. -/
def noRailP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB := constant _ BB false

/-- The run of the rail program is `noRail`. -/
theorem noRailProgram_run : noRailP.run = noRail := funext fun a => by simp [noRailP, noRail]

section Owner

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
    (listBitEncoding PieceB)) (listOneP : Program ℕ Bool NB BB)

/-- **The band system of the doubled ends of a recipe cut at a list of letters, as a program**, input
`((word program, recipe), cuts)`: the band system of the doubled ends with no letter set apart, and the cuts folded over
it at the numbers of the two states of the letter kind of every cut, read off the context of the recipe. -/
def ownerCutSysProgram : Program ((WordProgram × SymPlGH.Record.Direct.Expr) × List (ℕ × ℕ)) (System Bool)
    (prodBitEncoding (prodBitEncoding WPB exprBits) cutsB) sysB :=
  let I := prodBitEncoding (prodBitEncoding WPB exprBits) cutsB
  let wr : Program _ (WordProgram × SymPlGH.Record.Direct.Expr) I (prodBitEncoding WPB exprBits) := projectFirst _ _
  let cs : Program _ (List (ℕ × ℕ)) I cutsB := projectSecond _ _
  let S0 : Program _ (System Bool) I sysB := (endBandsProgram noRailP piecesP listOneP).comp wr
  let ctx : Program _ JCtx I jCtxB := (jctxProgram noRailP).comp wr
  let coords : Program _ (List (ℕ × ℕ)) I cutsB :=
    mapWithProgram cs ((cutCoordProgram (inProgram ctx) (entProgram LB) false).fanout (cutCoordProgram (inProgram ctx) (entProgram LB) true))
  (boundedFold sysB LB cutLetterProgram ([], [], []) ownerCutConstant 2).comp (S0.fanout coords)

/-- The run of the program is the capped fold of the cuts at the numbers read off the context. -/
theorem ownerCutSysProgram_run_fold (W : WordProgram) (R : SymPlGH.Record.Direct.Expr) (cuts : List (ℕ × ℕ)) :
    (ownerCutSysProgram piecesP listOneP).run ((W, R), cuts) =
      (boundedFold sysB LB cutLetterProgram ([], [], []) ownerCutConstant 2).run
        ((endBandsProgram noRailP piecesP listOneP).run (W, R),
          cuts.map fun c => (2 * (ctxOf noRail W R).nret + (ctxOf noRail W R).rb c.1 c.2,
            3 * (ctxOf noRail W R).nret + (ctxOf noRail W R).rb c.1 c.2)) := by
  simp only [ownerCutSysProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mapWithProgram_run,
    cutCoordProgram_run, inProgram_run, entProgram_run, jctxProgram_run, noRailProgram_run, Bool.false_eq_true, ↓reduceIte]

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The run of the program of the band system of the doubled ends cut at letters**: for letters of the recipe without
repetitions, a recipe typed for its circles and the pieces of the tables read by `piecesP`, it is the cut system. -/
theorem ownerCutSysProgram_run {W : WordProgram} {R : SymPlGH.Record.Direct.Expr} {cuts : List (ℕ × ℕ)}
    (TP : TablePieces listOne tsrc) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) (hR : R.CircleTyped W listOne tsrc) (hnd : cuts.Nodup)
    (hpos : ∀ c ∈ cuts, c ∈ Expr.positions W R) :
    (ownerCutSysProgram piecesP listOneP).run ((W, R), cuts) = cutSys W TP R cuts := by
  have hS0 : (endBandsProgram noRailP piecesP listOneP).run (W, R) = Expr.endBands W noRail TP R := by
    rw [endBandsProgram_run noRailP piecesP listOneP TP (fun _ => rfl) hP hL, noRailProgram_run]
  have hmap : (cuts.map fun c => (2 * (ctxOf noRail W R).nret + (ctxOf noRail W R).rb c.1 c.2,
      3 * (ctxOf noRail W R).nret + (ctxOf noRail W R).rb c.1 c.2)) = cuts.map (cutPair W R) := by
    refine List.map_congr_left fun c hc => ?_
    unfold cutPair
    rw [stateCoord_noRail (hpos c hc), stateCoord_noRail (hpos c hc)]
    simp only [↓reduceIte, Bool.false_eq_true]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  rw [ownerCutSysProgram_run_fold, hS0, hmap,
    boundedFold_run sysB LB cutLetterProgram ([], [], []) ownerCutConstant 2 _ _ (cutFold_bound TP hR hnd hpos),
    cutSys_eq_foldl]
  exact congrArg (fun f => List.foldl f (Expr.endBands W noRail TP R) (cuts.map (cutPair W R))) cutLetterProgram_step

end Owner

end SymPlGH.Record.Direct.OrbitKeys
