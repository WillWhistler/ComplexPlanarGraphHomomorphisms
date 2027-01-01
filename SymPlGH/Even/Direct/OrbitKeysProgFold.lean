module

public import SymPlGH.Even.Direct.OrbitKeysProgScan

/-!
# The nodes of the records of an owner as one fold

See Lemma 14.34.

Every record of the run steps of an owner writes at most `recCount` nodes and at most one new interval of copies for
every block, with numbers below any bound with room (`recStepE_grow`); with the length of each record read off its
entry, the numbers of the whole fold stay below one bound, and its states are polynomial in its input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CompileProg (NB BB cSlB LNB cRCB crecBits crecCode crecCodeProgram crecCodeProgram_run
  recBitsOKF_of_size ifProgram ifProgram_run lt_two_pow_of_size listBitEncoding_size_eq_sum)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (subP subP_run getDP getDP_run)

/-! ## Growth of the nodes of a record -/

/-- Halving does not lengthen the bits. -/
theorem bits_div_two_le (k : ℕ) : (k / 2).bits.length ≤ k.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size (Nat.div_le_self k 2)

/-- **The growth of a block repeated with alternation.** -/
theorem altRepD_grow {V n : ℕ} (d : List KNode) {Z : ℕ × ℕ} (k : ℕ) (b lead : Bool) (hZ1 : Z.1 < V) (hZ2 : Z.2 < V)
    (hr : n + d.length + 6 + 4 * k.bits.length ≤ V) : GrowOK V d (6 + 4 * k.bits.length) (altRepD n d Z k b lead) := by
  have hk2 := bits_div_two_le k
  cases b with
  | false => exact (pairRepD_grow (n := n) d k hZ1 hZ2 (by omega)).mono (by omega)
  | true =>
      have f := pairFlip_lt true hZ1 hZ2
      set Y := pairCatD n d (pairFlip true Z) Z with hY
      have hy : GrowOK V d 2 Y := pairCatD_grow (n := n) d f.1 f.2 hZ1 hZ2 (by omega)
      have hyl := hy.len
      obtain ⟨-, -, -, -, y1, y2⟩ := id hy
      set Rr := pairRepD n Y.1 Y.2 (k / 2) with hRr
      have hrp : GrowOK V Y.1 (2 + 4 * (k / 2).bits.length) Rr := pairRepD_grow (n := n) Y.1 (k / 2) y1 y2 (by omega)
      have hrl := hrp.len
      obtain ⟨-, -, -, -, r1, r2⟩ := id hrp
      have hyr := hy.trans hrp
      have c1 : GrowOK V Rr.1 2 (pairCatD n Rr.1 Z Rr.2) := pairCatD_grow (n := n) Rr.1 hZ1 hZ2 r1 r2 (by omega)
      have c2 : GrowOK V Rr.1 2 (pairCatD n Rr.1 Rr.2 (pairFlip true Z)) :=
        pairCatD_grow (n := n) Rr.1 r1 r2 f.1 f.2 (by omega)
      have e : altRepD n d Z k true lead = if k % 2 = 1 then (if lead then pairCatD n Rr.1 Z Rr.2 else
          pairCatD n Rr.1 Rr.2 (pairFlip true Z)) else Rr := rfl
      rw [e]
      split_ifs
      · exact (hyr.trans c1).mono (by omega)
      · exact (hyr.trans c2).mono (by omega)
      · exact hyr.mono (by omega)

/-- The repetition intervals of a block list headed by `b` are the overlap of `b` with the range
    from `lo` to `hi`, when it is nonempty, followed by the intervals of the rest. -/
theorem repIvs_cons (b : ℕ × ℕ × ℕ) (bs : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) :
    repIvs (b :: bs) lo hi = (if max lo b.2.1 < min hi (b.2.1 + b.2.2) then
      [(b.1, max lo b.2.1 - b.2.1, min hi (b.2.1 + b.2.2) - max lo b.2.1)] else []) ++ repIvs bs lo hi := by
  unfold repIvs
  rw [List.filterMap_cons]
  split_ifs <;> rfl

/-- The intervals of copies of a window have at most as many copies as the blocks. -/
theorem repLen_repIvs_le (blocks : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) :
    repLen (repIvs blocks lo hi) ≤ (blocks.map fun b => b.2.2).sum := by
  induction blocks with
  | nil => simp [repIvs, repLen]
  | cons b bs ih =>
      rw [repIvs_cons, repLen_append]
      simp only [List.map_cons, List.sum_cons]
      split_ifs with h
      · have e : repLen [(b.1, max lo b.2.1 - b.2.1, min hi (b.2.1 + b.2.2) - max lo b.2.1)] =
            min hi (b.2.1 + b.2.2) - max lo b.2.1 := by simp [repLen]
        rw [e]
        omega
      · have e : repLen ([] : List (ℕ × ℕ × ℕ)) = 0 := rfl
        rw [e]
        omega

/-- Every repetition interval comes from a block and lies inside it. -/
theorem mem_repIvs {blocks : List (ℕ × ℕ × ℕ)} {lo hi : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ repIvs blocks lo hi) :
    ∃ b ∈ blocks, x.1 = b.1 ∧ x.2.1 ≤ lo ∧ x.2.2 ≤ b.2.2 := by
  unfold repIvs at hx
  obtain ⟨b, hb, hbx⟩ := List.mem_filterMap.mp hx
  split_ifs at hbx with h
  cases hbx
  exact ⟨b, hb, rfl, by simp only; omega, by simp only; omega⟩

/-- There are at most as many repetition intervals as blocks. -/
theorem length_repIvs_le (blocks : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) : (repIvs blocks lo hi).length ≤ blocks.length :=
  List.length_filterMap_le _ _

/-- **The growth of the keys of the coordinates `P₀ ≤ μ < P₀ + h`.** -/
theorem isoLowerD_grow {V n R pb L : ℕ} (blocks : List (ℕ × ℕ × ℕ)) (d : List KNode) (rl : List (ℕ × ℕ × ℕ))
    (P₀ h : ℕ) (hV : 4 ≤ V) (hr : n + d.length + 6 ≤ V) (hp : pb + P₀ < V) (hh : h < V) (hR : R + repLen rl < V)
    (hblk : (blocks.map fun b => b.2.2).sum < V) :
    GrowOK V d 6 ((isoLowerD n R pb L blocks d rl P₀ h).1.1, (isoLowerD n R pb L blocks d rl P₀ h).2) ∧
      (isoLowerD n R pb L blocks d rl P₀ h).1.2 = rl ++ repIvs blocks (P₀ + min h (L - P₀) - L) (P₀ + h - L) := by
  have hiv := repLen_repIvs_le blocks (P₀ + min h (L - P₀) - L) (P₀ + h - L)
  set Ia := repIvs blocks (P₀ + min h (L - P₀) - L) (P₀ + h - L) with hIa
  set Pa := pairSubD n d (0, 1) (pb + P₀) (min h (L - P₀)) with hPa
  have ha : GrowOK V d 2 Pa := pairSubD_grow (n := n) d (x := (0, 1)) (by simp only; omega) (by simp only; omega) hp
    (by omega) (by omega)
  have hal := ha.len
  obtain ⟨-, -, -, -, a1, a2⟩ := id ha
  set Pb := pairSubD n Pa.1 (2, 3) (R + repLen rl) (repLen Ia) with hPb
  have hb : GrowOK V Pa.1 2 Pb := pairSubD_grow (n := n) Pa.1 (x := (2, 3)) (by simp only; omega)
    (by simp only; omega) hR (by omega) (by omega)
  have hbl := hb.len
  obtain ⟨-, -, -, -, b1, b2⟩ := id hb
  have hc : GrowOK V Pb.1 2 (pairCatD n Pb.1 Pa.2 Pb.2) := pairCatD_grow (n := n) Pb.1 a1 a2 b1 b2 (by omega)
  exact ⟨(ha.trans (hb.trans hc)).mono (by omega), rfl⟩

/-- **The growth of the keys of an isolated interval.** -/
theorem isoPartD_grow {V n R pb L : ℕ} (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (d : List KNode)
    (rl : List (ℕ × ℕ × ℕ)) (P₀ w : ℕ) (ρ : Bool) (f : ℕ) (hV : 4 ≤ V) (hr : n + d.length + 12 ≤ V)
    (hp : pb + P₀ < V) (hw : w < V) (hR : R + repLen rl < V) (hblk : (blocks.map fun b => b.2.2).sum < V) :
    GrowOK V d 12 ((isoPartD n R pb L blocks bits d rl P₀ w ρ f).1.1, (isoPartD n R pb L blocks bits d rl P₀ w ρ f).2) ∧
      ∃ h ≤ w, (isoPartD n R pb L blocks bits d rl P₀ w ρ f).1.2 =
        rl ++ repIvs blocks (P₀ + min h (L - P₀) - L) (P₀ + h - L) := by
  cases ρ with
  | false =>
      obtain ⟨hlo, hlr⟩ := isoLowerD_grow (n := n) (R := R) (pb := pb) (L := L) blocks d rl P₀ w hV (by omega) hp hw
        hR hblk
      exact ⟨hlo.mono (by omega), w, le_refl _, hlr⟩
  | true =>
      obtain ⟨hlo, hlr⟩ := isoLowerD_grow (n := n) (R := R) (pb := pb) (L := L) blocks d rl P₀ ((w + 1) / 2) hV
        (by omega) hp (by omega) hR hblk
      set Lo := isoLowerD n R pb L blocks d rl P₀ ((w + 1) / 2) with hLo
      have hll := hlo.len
      obtain ⟨-, -, -, -, l1, l2⟩ := id hlo
      simp only at hll l1 l2
      set Ps := pairSubD n Lo.1.1 Lo.2 0 (w / 2) with hPs
      have hs : GrowOK V Lo.1.1 2 Ps := pairSubD_grow (n := n) Lo.1.1 l1 l2 (by omega) (by omega) (by omega)
      have hsl := hs.len
      obtain ⟨-, -, -, -, s1, s2⟩ := id hs
      have fl := pairFlip_lt (bits f) s1 s2
      set Pr := pairRevD n Ps.1 (pairFlip (bits f) Ps.2) with hPr
      have hrv : GrowOK V Ps.1 2 Pr := pairRevD_grow (n := n) Ps.1 fl.1 fl.2 (by omega)
      have hrvl := hrv.len
      obtain ⟨-, -, -, -, v1, v2⟩ := id hrv
      have hc : GrowOK V Pr.1 2 (pairCatD n Pr.1 Lo.2 Pr.2) := pairCatD_grow (n := n) Pr.1 l1 l2 v1 v2 (by omega)
      exact ⟨(hlo.trans (hs.trans (hrv.trans hc))).mono (by omega), (w + 1) / 2, by omega, hlr⟩

/-- **The count of nodes a record writes**, at most. -/
def recCount : CRecord ℕ → ℕ
  | .iso _ _ _ => 14
  | .move _ _ _ _ => 6
  | .batch k _ sl _ => 12 + 4 * k.bits.length + 6 * sl.length

/-- The width of an isolation (zero at the other records). -/
def recW : CRecord ℕ → ℕ
  | .iso w _ _ => w
  | _ => 0

/-- **The numbers of a record written into nodes are below `V`.** -/
def RecNumsLT (V : ℕ) : CRecord ℕ → Prop
  | .iso w _ _ => w < V
  | .move l s _ _ => l < V ∧ s < V
  | .batch _ _ sl _ => (sl.map fun x => x.2.1).sum < V ∧ ∀ x ∈ sl, x.1 < V ∧ x.2.1 < V

/-- **The growth of the nodes and the intervals of one record**: at most `recCount` new nodes with numbers below
`V`, at most one new interval for every block, each in a block, its start at most the length and the width. -/
theorem recStepE_grow {V n R pb L : ℕ} (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (st : ESt) (r : CRecord ℕ)
    (len : ℕ) (hV : 4 ≤ V) (hq1 : st.2.2.1 < V) (hq2 : st.2.2.2 < V) (hr : n + st.1.length + recCount r ≤ V)
    (hp : pb + len < V) (hR : R + repLen st.2.1 < V) (hblk : (blocks.map fun b => b.2.2).sum < V)
    (hrec : RecNumsLT V r) :
    ∃ e es, (recStepE n R pb L blocks bits st (r, len)).1 = st.1 ++ e ∧ e.length ≤ recCount r ∧
      (∀ z ∈ e, KnodeLT V z) ∧ (recStepE n R pb L blocks bits st (r, len)).2.1 = st.2.1 ++ es ∧
      es.length ≤ blocks.length ∧ (∀ x ∈ es, ∃ b ∈ blocks, x.1 = b.1 ∧ x.2.1 ≤ len + recW r ∧ x.2.2 ≤ b.2.2) ∧
      (recStepE n R pb L blocks bits st (r, len)).2.2.1 < V ∧
        (recStepE n R pb L blocks bits st (r, len)).2.2.2 < V := by
  obtain ⟨d, rl, q⟩ := st
  simp only at hq1 hq2 hr hR ⊢
  cases r with
  | iso w ρ f =>
      simp only [RecNumsLT] at hrec
      simp only [recCount] at hr
      obtain ⟨hpt, h, hhw, hrl⟩ := isoPartD_grow (n := n) (R := R) (pb := pb) (L := L) blocks bits d rl len w ρ f hV
        (by omega) hp hrec hR hblk
      set P := isoPartD n R pb L blocks bits d rl len w ρ f with hP
      have hptl := hpt.len
      obtain ⟨-, -, -, -, p1, p2⟩ := id hpt
      simp only at hptl p1 p2
      have hc : GrowOK V P.1.1 2 (pairCatD n P.1.1 q P.2) := pairCatD_grow (n := n) P.1.1 hq1 hq2 p1 p2 (by omega)
      obtain ⟨e, he, hel, hlt, c1, c2⟩ := hpt.trans hc
      refine ⟨e, repIvs blocks (len + min h (L - len) - L) (len + h - L), he, by simp only [recCount]; omega, hlt,
        hrl, length_repIvs_le _ _ _, fun x hx => ?_, c1, c2⟩
      obtain ⟨b, hb, h1, h2, h3⟩ := mem_repIvs hx
      exact ⟨b, hb, h1, by simp only [recW]; omega, h3⟩
  | move l s ρ f =>
      simp only [RecNumsLT] at hrec
      simp only [recCount] at hr
      set Sp := slicePairD n d q s l ρ with hSp
      have hsp : GrowOK V d 4 Sp := slicePairD_grow (n := n) d ρ hq1 hq2 hrec.2 hrec.1 (by omega)
      have hspl := hsp.len
      obtain ⟨-, -, -, -, s1, s2⟩ := id hsp
      have fl := pairFlip_lt (bits f) s1 s2
      have hc : GrowOK V Sp.1 2 (pairCatD n Sp.1 q (pairFlip (bits f) Sp.2)) :=
        pairCatD_grow (n := n) Sp.1 hq1 hq2 fl.1 fl.2 (by omega)
      obtain ⟨e, he, hel, hlt, c1, c2⟩ := hsp.trans hc
      exact ⟨e, [], he, by simp only [recCount]; omega, hlt, by simp [recStepE, recStepD], by simp, by simp, c1, c2⟩
  | batch k t sl img =>
      simp only [RecNumsLT] at hrec
      simp only [recCount] at hr
      cases img with
      | true =>
          set Sb := pairSubD n d q (len - (sl.map fun x => x.2.1).sum) (sl.map fun x => x.2.1).sum with hSb
          have hsb : GrowOK V d 2 Sb := pairSubD_grow (n := n) d hq1 hq2 (by omega) hrec.1 (by omega)
          have hsbl := hsb.len
          obtain ⟨-, -, -, -, s1, s2⟩ := id hsb
          set Pt := altRepD n Sb.1 Sb.2 k (bits t) false with hPt
          have hpt : GrowOK V Sb.1 (6 + 4 * k.bits.length) Pt := altRepD_grow (n := n) Sb.1 k (bits t) false s1 s2
            (by omega)
          have hptl := hpt.len
          obtain ⟨-, -, -, -, p1, p2⟩ := id hpt
          have hc : GrowOK V Pt.1 2 (pairCatD n Pt.1 q Pt.2) := pairCatD_grow (n := n) Pt.1 hq1 hq2 p1 p2 (by omega)
          obtain ⟨e, he, hel, hlt, c1, c2⟩ := hsb.trans (hpt.trans hc)
          exact ⟨e, [], he, by simp only [recCount]; omega, hlt, by simp [recStepE, recStepD], by simp, by simp,
            c1, c2⟩
      | false =>
          set E0 := pairEmptyD n d with hE0
          have h0 : GrowOK V d 2 E0 := pairEmptyD_grow (n := n) d (by omega)
          have h0l := h0.len
          obtain ⟨-, -, -, -, e1, e2⟩ := id h0
          set Zs := sl.foldl (sliceStepD n bits q) E0 with hZs
          have hz : GrowOK V E0.1 (6 * sl.length) Zs := foldl_sliceStepD_grow (n := n) bits hq1 hq2 sl E0 hrec.2 e1 e2
            (by omega)
          have hzl := hz.len
          obtain ⟨-, -, -, -, z1, z2⟩ := id hz
          set Pt := altRepD n Zs.1 Zs.2 k (bits t) true with hPt
          have hpt : GrowOK V Zs.1 (6 + 4 * k.bits.length) Pt := altRepD_grow (n := n) Zs.1 k (bits t) true z1 z2
            (by omega)
          have hptl := hpt.len
          obtain ⟨-, -, -, -, p1, p2⟩ := id hpt
          have hc : GrowOK V Pt.1 2 (pairCatD n Pt.1 q Pt.2) := pairCatD_grow (n := n) Pt.1 hq1 hq2 p1 p2 (by omega)
          obtain ⟨e, he, hel, hlt, c1, c2⟩ := h0.trans (hz.trans (hpt.trans hc))
          exact ⟨e, [], he, by simp only [recCount]; omega, hlt, by simp [recStepE, recStepD], by simp, by simp,
            c1, c2⟩

/-! ## The fold of the records -/

/-- The fixed data of the fold: the numbers of nodes and copies before, the start of the port places and the length
of the target, the blocks of the recipe words and the parities of the codes. -/
abbrev Prm := ((ℕ × ℕ) × (ℕ × ℕ)) × (List (ℕ × ℕ × ℕ) × List Bool)

/-- The encoding of the fixed data of the fold. -/
abbrev prmB : BitEncoding Prm :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding NB NB)) (prodBitEncoding RepsB
    (listBitEncoding BB))

/-- The encoding of the state of the reconstruction without the length. -/
abbrev eStB : BitEncoding ESt := prodBitEncoding kNsB (prodBitEncoding RepsB prB)

/-- The encoding of the state of the fold. -/
abbrev fStB : BitEncoding (Prm × ESt) := prodBitEncoding prmB eStB

/-- The encoding of an entry of the fold: a record and the length before it. -/
abbrev fEntB : BitEncoding (CRecord ℕ × ℕ) := prodBitEncoding crecBits NB

/-- **One record of the fold**, with its fixed data. -/
def recStepF (s : (Prm × ESt) × (CRecord ℕ × ℕ)) : Prm × ESt :=
  (s.1.1, recStepE s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2.1 s.1.1.1.2.2 s.1.1.2.1 (fun f => s.1.1.2.2.getD f false) s.1.2
    s.2)

/-- Folding the record step program is folding the record step. -/
theorem foldl_recStepF (prm : Prm) : ∀ (cs : List (CRecord ℕ × ℕ)) (st : ESt),
    cs.foldl (fun s c => recStepF (s, c)) (prm, st) = (prm, cs.foldl (recStepE prm.1.1.1 prm.1.1.2 prm.1.2.1 prm.1.2.2
      prm.2.1 (fun f => prm.2.2.getD f false)) st)
  | [], _ => rfl
  | c :: cs, st => by
      rw [List.foldl_cons, List.foldl_cons]
      exact foldl_recStepF prm cs _

/-- One record of the fold, as a program. -/
def recClient0 : Program ((Prm × ESt) × (CRecord ℕ × ℕ)) (Prm × ESt) (prodBitEncoding fStB fEntB) fStB :=
  let I := prodBitEncoding fStB fEntB
  let prm : Program _ Prm I prmB := (projectFirst _ _).comp (projectFirst _ _)
  let nR : Program _ (ℕ × ℕ) I prB := (projectFirst _ _).comp ((projectFirst _ _).comp prm)
  let n : Program _ ℕ I NB := (projectFirst NB NB).comp nR
  let R : Program _ ℕ I NB := (projectSecond NB NB).comp nR
  let pbL : Program _ (ℕ × ℕ) I prB := (projectSecond _ _).comp ((projectFirst _ _).comp prm)
  let pb : Program _ ℕ I NB := (projectFirst NB NB).comp pbL
  let L : Program _ ℕ I NB := (projectSecond NB NB).comp pbL
  let blocks : Program _ (List (ℕ × ℕ × ℕ)) I RepsB := (projectFirst RepsB _).comp ((projectSecond _ _).comp prm)
  let bl : Program _ (List Bool) I (listBitEncoding BB) := (projectSecond RepsB _).comp ((projectSecond _ _).comp prm)
  let st : Program _ ESt I eStB := (projectSecond _ _).comp (projectFirst _ _)
  let d : Program _ (List KNode) I kNsB := (projectFirst kNsB _).comp st
  let rl : Program _ (List (ℕ × ℕ × ℕ)) I RepsB := (projectFirst RepsB prB).comp ((projectSecond kNsB _).comp st)
  let q : Program _ (ℕ × ℕ) I prB := (projectSecond RepsB prB).comp ((projectSecond kNsB _).comp st)
  let ent : Program _ (CRecord ℕ × ℕ) I fEntB := projectSecond _ _
  let len : Program _ ℕ I NB := (projectSecond crecBits NB).comp ent
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I cRCB :=
    crecCodeProgram.comp ((projectFirst crecBits NB).comp ent)
  let r1 : Program _ (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp code
  let r2 : Program _ (ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp r1
  let r3 : Program _ (ℕ × Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp r2
  let r4 : Program _ (Bool × Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond NB _).comp r3
  let r5 : Program _ (Bool × List (ℕ × ℕ × Bool × ℕ)) I _ := (projectSecond BB _).comp r4
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB _).comp r1
  let b : Program _ ℕ I NB := (projectFirst NB _).comp r2
  let c : Program _ ℕ I NB := (projectFirst NB _).comp r3
  let ρ : Program _ Bool I BB := (projectFirst BB _).comp r4
  let img : Program _ Bool I BB := (projectFirst BB _).comp r5
  let sl : Program _ (List (ℕ × ℕ × Bool × ℕ)) I (listBitEncoding cSlB) := (projectSecond BB _).comp r5
  let E := prodBitEncoding cSlB I
  let x2 : Program _ ℕ E NB := (projectFirst NB _).comp ((projectSecond NB _).comp (entProgram _))
  -- an isolation
  let pt := isoPartProgram n R pb L blocks bl d rl len a ρ c
  let rtI := pairCatProgram n (ilNodesProgram pt) q (ilPairProgram pt)
  let isoT : Program _ ESt I eStB := (nodesP rtI).fanout ((ilRepsProgram pt).fanout (pairP rtI))
  -- a move
  let rv := slicePairProgram n d q b a ρ
  let rtM := pairCatProgram n (nodesP rv) q (pairFlipProgram (getDP c bl false) (pairP rv))
  let mvT : Program _ ESt I eStB := (nodesP rtM).fanout (rl.fanout (pairP rtM))
  -- a batch of the image line
  let tot : Program _ ℕ I NB := naturalListSum.comp (mapWithProgram sl x2)
  let sb := pairSubProgram n d q (subP len tot) tot
  let ptI := altRepProgram n (nodesP sb) (pairP sb) a (getDP c bl false) (constant I BB false)
  let rtBI := pairCatProgram n (nodesP ptI) q (pairP ptI)
  let bimgT : Program _ ESt I eStB := (nodesP rtBI).fanout (rl.fanout (pairP rtBI))
  -- a batch of the source line
  let z := sliceFoldProgram n bl q sl d
  let ptS := altRepProgram n (nodesP z) (pairP z) a (getDP c bl false) (constant I BB true)
  let rtBS := pairCatProgram n (nodesP ptS) q (pairP ptS)
  let bsrcT : Program _ ESt I eStB := (nodesP rtBS).fanout (rl.fanout (pairP rtBS))
  prm.fanout (ifProgram (eqP tag (natProgram 0)) isoT (ifProgram (eqP tag (natProgram 1)) mvT (ifProgram img bimgT bsrcT)))

/-- Running the program `recClient0` on `s` returns `recStepF s`. -/
theorem recClient0_run (s : (Prm × ESt) × (CRecord ℕ × ℕ)) : recClient0.run s = recStepF s := by
  obtain ⟨⟨⟨⟨⟨n, R⟩, ⟨pb, L⟩⟩, ⟨blocks, bl⟩⟩, ⟨d, rl, q⟩⟩, ⟨r, len⟩⟩ := s
  cases r with
  | iso w ρ f =>
      simp [recClient0, recStepF, recStepE, recStepD, crecCode]
  | move l s ρ f =>
      simp [recClient0, recStepF, recStepE, recStepD, crecCode]
  | batch k t sl img =>
      cases img <;> simp [recClient0, recStepF, recStepE, recStepD, crecCode]

/-- One record of the fold, its run the step. -/
def recClient : Program ((Prm × ESt) × (CRecord ℕ × ℕ)) (Prm × ESt) (prodBitEncoding fStB fEntB) fStB :=
  recClient0.transport recStepF recClient0_run

end SymPlGH.Record.Direct.OrbitKeys
