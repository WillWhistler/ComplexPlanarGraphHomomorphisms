module

public import SymPlGH.Paper.Section14RecordProgramFormsFacesP
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundFaces
public import SymPlGH.Paper.Section14RecordEntranceRunInvFaces
public import SymPlGH.Paper.Section14RecordEntranceRunInvSectors

/-!
# The words of the rotations of the entrance with forms (proof of Lemma 14.21)

Every rotation of a sector or of a pair of sectors of `D₀` is across a node of the program that is the dual of a class
wire of its site: the word of the node is that class wire, inverse. So the words that the machines give at the
rotations are the words of the program of `D₀` with its bank leaves (`sectorPFT_wordsAt`, `pairPFT_wordsAt`,
`facesWordsAt_seed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run isNatProgram isNatProgram_run ltP ltP_run)

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B) (x : Input D) (banks : List ℕ)

/-- The words of the program of `D₀` with its bank leaves. -/
abbrev baseWd : ℕ → Word := (entranceBase C x (siteWeight x w) K banks).program.word

theorem dualWord_one_false (c : ℕ) : WordNode.dualWord [(c, false)] = [(c, true)] := rfl

/-- The word of the dual of the class wire `W_{s,j}` of a site. -/
theorem baseWd_class (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ halfDegree x v) :
    baseWd x banks (C := C) (w := w) (K := K) (siteOffset x v + (halfDegree x v + j)) =
      [(C.classWire (shoreSide v) (halfDegree x v) j, true)] := by
  have hl := site_lt C x (siteWeight x w) v (halfDegree x v + j) (by omega)
  rw [baseWd, baseWord_lt (K := K) (banks := banks) hl, word_site_dual C x (siteWeight x w) v j h1 h2,
    entrance_word_class C x (siteWeight x w) v j h1 h2, dualWord_one_false]

/-- The word of the incidence leg of a sector. -/
theorem baseWd_keepDual (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hk : k < halfDegree x v) :
    baseWd x banks (C := C) (w := w) (K := K) (keepDual (halfDegree x v) (siteOffset x v) k) =
      [(if k = 0 then C.classWire (shoreSide v) (halfDegree x v) 1 else C.classWire (shoreSide v) 1 1, true)] := by
  have hl := keepDual_lt (C := C) (wt := siteWeight x w) v hk
  rw [baseWd, baseWord_lt (K := K) (banks := banks) hl, word_keepDual C x (siteWeight x w) v k hk]
  unfold keepNode
  split_ifs with h0
  · rw [entrance_word_class C x (siteWeight x w) v 1 le_rfl (by omega), dualWord_one_false]
  · rw [show siteOffset x v + 2 * halfDegree x v + k = siteOffset x v + (2 * halfDegree x v + k) by omega,
      entrance_word_kept C x (siteWeight x w) v k (by omega) hk, dualWord_one_false]

/-- The words of the duals of the class wires of the sites and of the incidence legs of the sectors. -/
structure SiteWords (wd : ℕ → Word) : Prop where
  cls : ∀ (v : PublicExteriorSite (seedGraph x)) (j : ℕ), 1 ≤ j → j ≤ halfDegree x v →
    wd (siteOffset x v + (halfDegree x v + j)) = [(C.classWire (shoreSide v) (halfDegree x v) j, true)]
  keep : ∀ (v : PublicExteriorSite (seedGraph x)) (k : ℕ), k < halfDegree x v →
    wd (keepDual (halfDegree x v) (siteOffset x v) k) =
      [(if k = 0 then C.classWire (shoreSide v) (halfDegree x v) 1 else C.classWire (shoreSide v) 1 1, true)]

theorem siteWords_base : SiteWords x (C := C) (baseWd x banks (C := C) (w := w) (K := K)) :=
  ⟨fun v j h1 h2 => baseWd_class x banks v j h1 h2, fun v k hk => baseWd_keepDual x banks v k hk⟩

/-- The words of the program of `D₀`. -/
abbrev atWd : ℕ → Word := (entranceAt C x (siteWeight x w)).program.word

theorem siteWords_at : SiteWords x (C := C) (atWd x (C := C) (w := w)) := by
  refine ⟨fun v j h1 h2 => ?_, fun v k hk => ?_⟩
  · rw [atWd, word_site_dual C x (siteWeight x w) v j h1 h2, entrance_word_class C x (siteWeight x w) v j h1 h2,
      dualWord_one_false]
  · rw [atWd, word_keepDual C x (siteWeight x w) v k hk]
    unfold keepNode
    split_ifs with h0
    · rw [entrance_word_class C x (siteWeight x w) v 1 le_rfl (by omega), dualWord_one_false]
    · rw [show siteOffset x v + 2 * halfDegree x v + k = siteOffset x v + (2 * halfDegree x v + k) by omega,
        entrance_word_kept C x (siteWeight x w) v k (by omega) hk, dualWord_one_false]

/-- The words at the rotations of a sector, from the tables. -/
theorem sectorPFT_wordsAt_of (wd : ℕ → Word) (a : DartIn)
    (h1 : (tSite a.2 a.1).2.2.length ≠ 1 → tSector a.2 a.1 ≠ 0 →
      tSector a.2 a.1 + 1 < (tSite a.2 a.1).2.2.length →
      wd (tOffset a.2 (tSiteIdx a.2 a.1) + (tSite a.2 a.1).2.2.length + (tSector a.2 a.1 + 1)) =
        [(C.classWire (tSite a.2 a.1).1 (tSite a.2 a.1).2.2.length (tSector a.2 a.1 + 1), true)])
    (h2 : (tSite a.2 a.1).2.2.length ≠ 1 → tSector a.2 a.1 ≠ 0 →
      ¬ tSector a.2 a.1 + 1 < (tSite a.2 a.1).2.2.length →
      wd (tOffset a.2 (tSiteIdx a.2 a.1) + 2 * (tSite a.2 a.1).2.2.length) =
        [(C.classWire (tSite a.2 a.1).1 (tSite a.2 a.1).2.2.length (tSite a.2 a.1).2.2.length, true)]) :
    (sectorPFT M).WordsAt wd a := by
  simp only [sectorPFT, PFTree.WordsAt, isNatProgram_run, ltP_run, dartHalfP_run, sectorP_run, dartOffsetP_run,
    addP_run, natProgram_run, natMulProgram_run, dualLetterProgram_run, dartClassP_run]
  by_cases e1 : (tSite a.2 a.1).2.2.length = 1
  · simp [e1]
  by_cases e2 : tSector a.2 a.1 = 0
  · simp [e1, e2]
  by_cases e3 : tSector a.2 a.1 + 1 < (tSite a.2 a.1).2.2.length
  · simp only [e1, e2, e3, decide_false, decide_true, Bool.false_eq_true, if_false, if_true, true_and]
    exact (h1 e1 e2 e3).symm
  · simp only [e1, e2, e3, decide_false, Bool.false_eq_true, if_false, true_and, and_true]
    exact (h2 e1 e2 e3).symm

attribute [local irreducible] halfDegree siteBlacks siteOffset seedSites

/-- **The words at the rotations of the sector of an unshaded dart.** -/
theorem sectorPFT_wordsAt {wd : ℕ → Word} (hwd : SiteWords x (C := C) wd) (d : Fin (board D x).dartCount)
    (hd : icol x d = false) : (sectorPFT M).WordsAt wd (d.val, seedTables x) := by
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := sectorIndex_lt x d hd
  have hs := tSite_seed x d
  have ho := tOffset_seed x (dartSite x d)
  have hsi := tSiteIdx_seed x d
  have hse := tSector_seed x d
  have hh : (siteBlacks x (dartSite x d)).length = halfDegree x (dartSite x d) := by unfold halfDegree; rfl
  refine sectorPFT_wordsAt_of M _ _ (fun e1 e2 e3 => ?_) (fun e1 e2 e3 => ?_) <;>
    simp only [hs, hsi, ho, hse, hh] at e1 e2 e3 ⊢
  · have := hwd.cls (dartSite x d) (sectorIndex x d + 1) (by omega) e3.le
    rw [Nat.add_assoc]; exact this
  · have hm : 1 ≤ halfDegree x (dartSite x d) := by omega
    have := hwd.cls (dartSite x d) (halfDegree x (dartSite x d)) hm le_rfl
    rw [show siteOffset x (dartSite x d) + 2 * halfDegree x (dartSite x d) =
      siteOffset x (dartSite x d) + (halfDegree x (dartSite x d) + halfDegree x (dartSite x d)) by omega]
    have e : sectorIndex x d + 1 = halfDegree x (dartSite x d) := by omega
    exact this

/-- **The words at the rotations of the pair of sectors at two unshaded darts.** -/
theorem pairPFT_wordsAt {wd : ℕ → Word} (hwd : SiteWords x (C := C) wd) (dR dL : Fin (board D x).dartCount)
    (hR : icol x dR = false) (hL : icol x dL = false) : (pairPFT M).WordsAt wd ((dR.val, dL.val), seedTables x) := by
  have hkd : ∀ d : Fin (board D x).dartCount, icol x d = false →
      [((keepWireP M).run (d.val, seedTables x), true)] =
        wd (dartKeepDualP.run (d.val, seedTables x)) := by
    intro d hd
    have hk : sectorIndex x d < halfDegree x (dartSite x d) := sectorIndex_lt x d hd
    have hh : (siteBlacks x (dartSite x d)).length = halfDegree x (dartSite x d) := by unfold halfDegree; rfl
    rw [dartKeepDualP_run, keepWireP_run, tDartKeepDual_seed]
    simp only [tSite_seed, tSector_seed, hh, dartKeepDual]
    exact (hwd.keep (dartSite x d) (sectorIndex x d) hk).symm
  simp only [pairPFT, PFTree.WordsAt, PFTree.wordsAt_comap, pairRP_run, pairLP_run, Program.comp_run,
    Function.comp_apply, dualLetterProgram_run]
  exact ⟨⟨⟨⟨trivial, hkd dR hR⟩, sectorPFT_wordsAt M x hwd dR hR⟩, hkd dL hL⟩, sectorPFT_wordsAt M x hwd dL hL⟩

/-- **The words at the rotations of the faces of `D₀`** are those of its program with the bank leaves. -/
theorem facesWordsAt_seed {wd : ℕ → Word} (hwd : SiteWords x (C := C) wd) : FacesWordsAt M wd (seedTables x) := by
  classical
  intro i hi p hp
  rw [tStarts_seed] at hi hp
  rw [List.length_map] at hi
  have hgd : ((faceStarts x).map Fin.val).getD i 0 = ((faceStarts x)[i]'hi).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  rw [hgd] at hp
  set s := (faceStarts x)[i]'hi
  have hsm : s ∈ faceStarts x := List.getElem_mem hi
  rw [facePairsP_run] at hp
  simp only [tWalk_seed, ← List.map_reverse, List.mem_map, List.mem_range, List.length_map] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  set l := (faceWalk x s).reverse
  have hun : ∀ j (hj : j < l.length), icol x (l[j]'hj) = false := by
    intro j hj
    apply unshaded_of_mem_walks x
    exact List.mem_flatMap.2 ⟨s, hsm, List.mem_reverse.1 (List.getElem_mem hj)⟩
  have h1 : 2 * k < l.length := by omega
  have h2 : 2 * k + 1 < l.length := by omega
  have e1 : (l.map Fin.val).getD (2 * k) 0 = (l[2 * k]'h1).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1]; rfl
  have e2 : (l.map Fin.val).getD (2 * k + 1) 0 = (l[2 * k + 1]'h2).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h2]; rfl
  simp only [e1, e2]
  exact pairPFT_wordsAt M x hwd _ _ (hun _ h1) (hun _ h2)

end SymPlGH.Paper.Section14Record
