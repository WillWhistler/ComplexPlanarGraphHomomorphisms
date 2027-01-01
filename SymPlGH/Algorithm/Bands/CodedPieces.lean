module

public import SymPlGH.Algorithm.Bands.Doubled
public import SymPlGH.Algorithm.Bands.Matching
public import SymPlGH.Algorithm.Bands.Unique

/-!
# Band systems from coded pieces

See Section 17. Bands with the identity on the remaining gaps give a two-line interval description. A
**coded piece** is a piece of a matching (domain start, image start, length, order) with the code of the function
carried along it. Pieces whose domains tile `[0, M)` and which agree with a permutation `F` of `[0, M)` (`Tiling`) are
the bands of a system whose permutation is `F` and whose code at every coordinate is that of its piece (`ofCoded_spec`).

Two constructions keep a tiling: the identity on the gaps of pieces agreeing with `F` where they are defined, `F` being
the identity elsewhere (`withGaps`, `tiling_withGaps`); and setting the code at single coordinates by splitting their
pieces there (`splitAt`, `overrideAll`, `tiling_overrideAll`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Codes at coordinates -/

namespace System

variable {B : Type}

/-- The code of the band of a coordinate. -/
def codeAt (S : System B) (x : ℕ) : Option B := (S.bandAt x).bind S.fnOf

/-- A position carrying a code lies in a band whose code is that one. -/
theorem exists_band_of_codeAt {S : System B} {x : ℕ} {c : B} (h : S.codeAt x = some c) :
    ∃ i, S.bandAt x = some i ∧ S.fnOf i = some c := by
  unfold codeAt at h
  cases hb : S.bandAt x with
  | none => rw [hb] at h; exact absurd h (by simp)
  | some i => rw [hb] at h; exact ⟨i, rfl, h⟩

/-- A position in a band with a code carries that code. -/
theorem codeAt_of_band {S : System B} {x i : ℕ} {c : B} (hi : S.bandAt x = some i) (hc : S.fnOf i = some c) :
    S.codeAt x = some c := by
  unfold codeAt
  rw [hi]
  exact hc

end System

/-! ## Coded pieces -/

/-- **A coded piece**: a piece of a matching with the code of its band. -/
abbrev CPiece (B : Type) := Piece × B

variable {B : Type}

/-- The domain of a coded piece, as an interval `(start, length)`. -/
abbrev cdom (q : CPiece B) : ℕ × ℕ := (q.1.1, q.1.2.2.1)

/-- A position lies in the domain of a coded piece exactly when it lies between the piece's start
    and its start plus its length. -/
theorem inIv_cdom {y : ℕ} {q : CPiece B} : InIv y (cdom q) ↔ q.1.1 ≤ y ∧ y < q.1.1 + q.1.2.2.1 := Iff.rfl

/-- The band of a coded piece. -/
def cpBand (q : CPiece B) : IBand B := (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2)

/-- **The band system of coded pieces.** -/
def ofCoded (ps : List (CPiece B)) : System B := System.ofIntervals (ps.map cpBand)

/-- **Coded pieces tiling a permutation** `F` of `[0, M)`: positive domains inside `[0, M)`, pairwise disjoint and
covering `[0, M)`, each piece sending a coordinate of its domain to its image under `F`. -/
structure Tiling (M : ℕ) (F : ℕ → ℕ) (ps : List (CPiece B)) : Prop where
  pos : ∀ q ∈ ps, 0 < q.1.2.2.1
  dom_le : ∀ q ∈ ps, q.1.1 + q.1.2.2.1 ≤ M
  dom_disj : ps.Pairwise fun q q' => ∀ y, ¬ (InIv y (cdom q) ∧ InIv y (cdom q'))
  cover : ∀ x < M, ∃ q ∈ ps, InIv x (cdom q)
  agree : ∀ q ∈ ps, ∀ x, InIv x (cdom q) → pieceAt x q.1 = some (F x)

/-- At an offset `t` below the length of a piece, the piece takes the value `start + t`, or `start
    + length - 1 - t` when the piece is reversed. -/
theorem pieceAt_of_offset {p : Piece} {t : ℕ} (ht : t < p.2.2.1) :
    pieceAt (p.1 + t) p = some (p.2.1 + if p.2.2.2 then p.2.2.1 - 1 - t else t) := by
  unfold pieceAt
  rw [ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]

/-- **The system of a tiling** is well formed, of size `M`, with the permutation `F` and at every coordinate the code of
its piece. -/
theorem ofCoded_spec {M : ℕ} {F : ℕ → ℕ} {ps : List (CPiece B)} (hF : PermOn F M) (h : Tiling M F ps) :
    (ofCoded ps).WF ∧ (ofCoded ps).size = M ∧ (∀ x < M, (ofCoded ps).perm x = F x) ∧
      ∀ q ∈ ps, ∀ x, InIv x (cdom q) → (ofCoded ps).codeAt x = some q.2 := by
  set L := ps.map cpBand with hL
  have hlen : L.length = ps.length := by rw [hL, List.length_map]
  have hget : ∀ i (hi : i < L.length), L[i] = cpBand (ps[i]'(by omega)) := fun i hi => by
    simp only [hL, List.getElem_map]
  have hdomdisj : (ps.map cdom).Pairwise fun p q => ∀ y, ¬ (InIv y p ∧ InIv y q) := by
    rw [List.pairwise_map]; exact h.dom_disj
  have htot : System.iTotal L = M := by
    have := sum_len_of_partition M (ps.map cdom) hdomdisj
      (fun p hp => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h.dom_le q hq)
      (fun y hy => by obtain ⟨q, hq, hyq⟩ := h.cover y hy; exact ⟨cdom q, List.mem_map.mpr ⟨q, hq, rfl⟩, hyq⟩)
    rw [← this]
    unfold System.iTotal
    rw [hL, List.map_map, List.map_map]
    rfl
  -- the images of the pieces are the images of their domains under `F`
  have himg : ∀ q ∈ ps, ∀ y, InIv y (q.1.2.1, q.1.2.2.1) → ∃ x, InIv x (cdom q) ∧ F x = y := by
    intro q hq y hy
    obtain ⟨x, hx⟩ := exists_pieceAt_eq (p := q.1) hy
    have hxd : InIv x (cdom q) := by
      by_contra hn
      rw [pieceAt_eq_none_iff.mpr hn] at hx
      exact absurd hx (by simp)
    exact ⟨x, hxd, Option.some.inj ((h.agree q hq x hxd).symm.trans hx)⟩
  have hdisjS : ∀ i (hi : i < L.length) j (hj : j < L.length), i ≠ j → ∀ y,
      ¬ (L[i].1 ≤ y ∧ y < L[i].1 + L[i].2.2.1 ∧ L[j].1 ≤ y ∧ y < L[j].1 + L[j].2.2.1) := by
    intro i hi j hj hij y hy
    rw [hget i hi, hget j hj] at hy
    have := disj_of_pairwise' hdomdisj i (by simpa using (show i < ps.length by omega)) j
      (by simpa using (show j < ps.length by omega)) hij y
    simp only [List.getElem_map] at this
    exact this ⟨⟨hy.1, hy.2.1⟩, ⟨hy.2.2.1, hy.2.2.2⟩⟩
  have hdisjI : ∀ i (hi : i < L.length) j (hj : j < L.length), i ≠ j → ∀ y,
      ¬ (L[i].2.1 ≤ y ∧ y < L[i].2.1 + L[i].2.2.1 ∧ L[j].2.1 ≤ y ∧ y < L[j].2.1 + L[j].2.2.1) := by
    intro i hi j hj hij y hy
    rw [hget i hi, hget j hj] at hy
    have hi' : i < ps.length := by omega
    have hj' : j < ps.length := by omega
    obtain ⟨x, hx, hFx⟩ := himg _ (List.getElem_mem hi') y ⟨hy.1, hy.2.1⟩
    obtain ⟨x', hx', hFx'⟩ := himg _ (List.getElem_mem hj') y ⟨hy.2.2.1, hy.2.2.2⟩
    have hxM : x < M := by have := h.dom_le _ (List.getElem_mem hi'); simp only [inIv_cdom] at hx; omega
    have hxM' : x' < M := by have := h.dom_le _ (List.getElem_mem hj'); simp only [inIv_cdom] at hx'; omega
    have hxx : x = x' := hF.inj hxM hxM' (hFx.trans hFx'.symm)
    subst hxx
    have := disj_of_pairwise' hdomdisj i (by simpa using hi') j (by simpa using hj') hij x
    simp only [List.getElem_map] at this
    exact this ⟨hx, hx'⟩
  have hposL : ∀ b ∈ L, 0 < b.2.2.1 := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact h.pos q hq
  have hinS : ∀ b ∈ L, b.1 + b.2.2.1 ≤ System.iTotal L := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    rw [htot]
    exact h.dom_le q hq
  have hinI : ∀ b ∈ L, b.2.1 + b.2.2.1 ≤ System.iTotal L := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    rw [htot]
    have hp := h.pos q hq
    obtain ⟨x, hx, hFx⟩ := himg q hq (q.1.2.1 + q.1.2.2.1 - 1) ⟨by omega, by omega⟩
    have hxM : x < M := by have := h.dom_le q hq; simp only [inIv_cdom] at hx; omega
    have := hF.lt x hxM
    show q.1.2.1 + q.1.2.2.1 ≤ M
    omega
  obtain ⟨hwf, hsize, hst⟩ := System.ofIntervals_spec hposL hdisjS hinS hdisjI hinI
  have hsize' : (ofCoded ps).size = M := by rw [ofCoded, hsize, htot]
  -- the coordinates of a piece
  have hat : ∀ i (hi : i < ps.length) t, t < (ps[i]).1.2.2.1 →
      (ofCoded ps).perm ((ps[i]).1.1 + t) = F ((ps[i]).1.1 + t) ∧
        (ofCoded ps).codeAt ((ps[i]).1.1 + t) = some (ps[i]).2 := by
    intro i hi t ht
    have hiL : i < L.length := by omega
    have hLi := hget i hiL
    have ht' : t < L[i].2.2.1 := by rw [hLi]; exact ht
    obtain ⟨hp, hb⟩ := ofIntervals_at hwf hst hiL ht'
    obtain ⟨-, -, -, -, hfn⟩ := hst i hiL
    have hagree := h.agree _ (List.getElem_mem hi) ((ps[i]).1.1 + t)
      ⟨Nat.le_add_right _ _, by show (ps[i]).1.1 + t < (ps[i]).1.1 + (ps[i]).1.2.2.1; omega⟩
    rw [pieceAt_of_offset ht] at hagree
    simp only [hLi, cpBand] at hp hb hfn
    refine ⟨?_, ?_⟩
    · show (System.ofIntervals L).perm _ = _
      rw [hp]
      exact Option.some.inj hagree
    · show (System.ofIntervals L).codeAt _ = _
      exact System.codeAt_of_band hb hfn
  refine ⟨hwf, hsize', fun x hx => ?_, fun q hq x hx => ?_⟩
  · obtain ⟨q, hq, hxq⟩ := h.cover x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have := (hat i hi (x - (ps[i]).1.1) (by simp only [inIv_cdom] at hxq; omega)).1
    rwa [Nat.add_sub_cancel' hxq.1] at this
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have := (hat i hi (x - (ps[i]).1.1) (by simp only [inIv_cdom] at hx; omega)).2
    rwa [Nat.add_sub_cancel' hx.1] at this

/-! ## Completing by the identity on the gaps -/

/-! ## Setting the code at single coordinates -/

/-- The part of a coded piece before a coordinate of its domain. -/
def splitLeft (z : ℕ) (q : CPiece B) : CPiece B :=
  ((q.1.1, if q.1.2.2.2 then q.1.2.1 + q.1.2.2.1 - (z - q.1.1) else q.1.2.1, z - q.1.1, q.1.2.2.2), q.2)

/-- The part of a coded piece after a coordinate of its domain. -/
def splitRight (z : ℕ) (q : CPiece B) : CPiece B :=
  ((z + 1, if q.1.2.2.2 then q.1.2.1 else q.1.2.1 + (z - q.1.1) + 1, q.1.1 + q.1.2.2.1 - (z + 1), q.1.2.2.2), q.2)

/-- A coordinate of a coded piece alone, with the code `c`. -/
def splitMid (z : ℕ) (c : B) (q : CPiece B) : CPiece B := ((z, (pieceAt z q.1).getD 0, 1, false), c)

/-- **A coded piece split at a coordinate of its domain**, the coordinate alone with the code `c`, the two sides keeping
their code; a piece not containing the coordinate is kept. -/
def splitAt (z : ℕ) (c : B) (q : CPiece B) : List (CPiece B) :=
  if q.1.1 ≤ z ∧ z < q.1.1 + q.1.2.2.1 then
    (if q.1.1 < z then [splitLeft z q] else []) ++ [splitMid z c q] ++
      (if z + 1 < q.1.1 + q.1.2.2.1 then [splitRight z q] else [])
  else [q]

/-- A position inside the interval of a piece reads that piece's data. -/
theorem pieceAt_eq_of_inIv {x : ℕ} {p : Piece} (h : p.1 ≤ x ∧ x < p.1 + p.2.2.1) :
    pieceAt x p = some (p.2.1 + if p.2.2.2 then p.2.2.1 - 1 - (x - p.1) else x - p.1) := by
  unfold pieceAt
  rw [ite_eq_left h]

/-- The left split of a coded piece agrees with the piece on its domain. -/
theorem pieceAt_splitLeft {z x : ℕ} {q : CPiece B} (hz : z < q.1.1 + q.1.2.2.1) (hx : InIv x (cdom (splitLeft z q))) :
    pieceAt x (splitLeft z q).1 = pieceAt x q.1 := by
  obtain ⟨⟨d, i, l, r⟩, cq⟩ := q
  simp only [splitLeft, inIv_cdom] at hx hz ⊢
  rw [pieceAt_eq_of_inIv (p := (d, _, _, r)) (by simp only; omega), pieceAt_eq_of_inIv (p := (d, i, l, r))
    (by simp only; omega)]
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]; omega

/-- The right split of a coded piece agrees with the piece on its domain. -/
theorem pieceAt_splitRight {z x : ℕ} {q : CPiece B} (hz : q.1.1 ≤ z) (hx : InIv x (cdom (splitRight z q))) :
    pieceAt x (splitRight z q).1 = pieceAt x q.1 := by
  obtain ⟨⟨d, i, l, r⟩, cq⟩ := q
  simp only [splitRight, inIv_cdom] at hx hz ⊢
  rw [pieceAt_eq_of_inIv (p := (z + 1, _, _, r)) (by simp only; omega), pieceAt_eq_of_inIv (p := (d, i, l, r))
    (by simp only; omega)]
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] <;> omega

/-- The middle split of a coded piece agrees with the piece on its domain. -/
theorem pieceAt_splitMid {z x : ℕ} {c : B} {q : CPiece B} (hz : InIv z (cdom q)) (hx : InIv x (cdom (splitMid z c q))) :
    pieceAt x (splitMid z c q).1 = pieceAt x q.1 := by
  simp only [splitMid, inIv_cdom] at hx
  have hxz : x = z := by omega
  subst hxz
  obtain ⟨y, hy⟩ := pieceAt_isSome hz
  simp only [splitMid]
  rw [hy, pieceAt_eq_of_inIv (p := (x, _, 1, false)) (by simp only; omega)]
  simp

/-- The pieces of a split piece: inside its domain, agreeing with it, the coordinate alone with the new code and every
other coordinate in a piece with the old code. -/
theorem splitAt_spec (z : ℕ) (c : B) (q : CPiece B) (hq : 0 < q.1.2.2.1) :
    (∀ q' ∈ splitAt z c q, 0 < q'.1.2.2.1 ∧ q.1.1 ≤ q'.1.1 ∧ q'.1.1 + q'.1.2.2.1 ≤ q.1.1 + q.1.2.2.1) ∧
      (splitAt z c q).Pairwise (fun a b => ∀ y, ¬ (InIv y (cdom a) ∧ InIv y (cdom b))) ∧
      (∀ x, InIv x (cdom q) → ∃ q' ∈ splitAt z c q, InIv x (cdom q') ∧ q'.2 = (if x = z then c else q.2)) ∧
      (∀ q' ∈ splitAt z c q, ∀ x, InIv x (cdom q') → pieceAt x q'.1 = pieceAt x q.1) := by
  by_cases hz : q.1.1 ≤ z ∧ z < q.1.1 + q.1.2.2.1
  · have hsplit : splitAt z c q = (if q.1.1 < z then [splitLeft z q] else []) ++ [splitMid z c q] ++
        (if z + 1 < q.1.1 + q.1.2.2.1 then [splitRight z q] else []) := by
      unfold splitAt; rw [ite_eq_left hz]
    rw [hsplit]
    have hmem : ∀ q', q' ∈ (if q.1.1 < z then [splitLeft z q] else []) ++ [splitMid z c q] ++
        (if z + 1 < q.1.1 + q.1.2.2.1 then [splitRight z q] else []) ↔
        (q.1.1 < z ∧ q' = splitLeft z q) ∨ q' = splitMid z c q ∨ (z + 1 < q.1.1 + q.1.2.2.1 ∧ q' = splitRight z q) := by
      intro q'
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
      tauto
    refine ⟨fun q' hq' => ?_, ?_, fun x hx => ?_, fun q' hq' x hx => ?_⟩
    · rcases (hmem q').mp hq' with ⟨hlt, rfl⟩ | rfl | ⟨hlt, rfl⟩ <;>
        simp only [splitLeft, splitMid, splitRight] <;> omega
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨by split_ifs <;> simp, List.pairwise_singleton _ _, ?_⟩, by split_ifs <;> simp, ?_⟩
      · intro a ha b hb y hy
        rw [List.mem_ite_nil_right, List.mem_singleton] at ha
        rw [List.mem_singleton] at hb
        obtain ⟨-, rfl⟩ := ha
        subst hb
        simp only [inIv_cdom, splitLeft, splitMid] at hy
        omega
      · intro a ha b hb y hy
        rw [List.mem_ite_nil_right, List.mem_singleton] at hb
        obtain ⟨-, rfl⟩ := hb
        rcases List.mem_append.mp ha with ha | ha
        · rw [List.mem_ite_nil_right, List.mem_singleton] at ha
          obtain ⟨-, rfl⟩ := ha
          simp only [inIv_cdom, splitLeft, splitRight] at hy
          omega
        · rw [List.mem_singleton] at ha
          subst ha
          simp only [inIv_cdom, splitMid, splitRight] at hy
          omega
    · simp only [inIv_cdom] at hx
      rcases Nat.lt_trichotomy x z with hxz | rfl | hxz
      · refine ⟨splitLeft z q, (hmem _).mpr (Or.inl ⟨by omega, rfl⟩), ?_, ?_⟩
        · simp only [inIv_cdom, splitLeft]; omega
        · rw [ite_eq_right (by omega)]; rfl
      · exact ⟨splitMid x c q, (hmem _).mpr (Or.inr (Or.inl rfl)), by simp only [inIv_cdom, splitMid]; omega,
          by simp [splitMid]⟩
      · refine ⟨splitRight z q, (hmem _).mpr (Or.inr (Or.inr ⟨by omega, rfl⟩)), ?_, ?_⟩
        · simp only [inIv_cdom, splitRight]; omega
        · rw [ite_eq_right (by omega)]; rfl
    · rcases (hmem q').mp hq' with ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩
      · exact pieceAt_splitLeft hz.2 hx
      · exact pieceAt_splitMid hz hx
      · exact pieceAt_splitRight hz.1 hx
  · have hsplit : splitAt z c q = [q] := by unfold splitAt; rw [ite_eq_right hz]
    rw [hsplit]
    refine ⟨fun q' hq' => ?_, List.pairwise_singleton _ _, fun x hx => ⟨q, List.mem_singleton_self _, hx, ?_⟩,
      fun q' hq' x _ => by rw [List.mem_singleton.mp hq']⟩
    · rw [List.mem_singleton.mp hq']; exact ⟨hq, le_rfl, le_rfl⟩
    · rw [ite_eq_right]
      rintro rfl
      exact hz hx

/-- **Splitting every piece at a coordinate keeps a tiling**; the coordinate gets the new code, every other
coordinate keeps its code. -/
theorem tiling_splitAll {M : ℕ} {F : ℕ → ℕ} {ps : List (CPiece B)} (h : Tiling M F ps) (z : ℕ) (c : B) :
    Tiling M F (ps.flatMap (splitAt z c)) ∧
      ∀ q ∈ ps, ∀ x, InIv x (cdom q) →
        ∃ q' ∈ ps.flatMap (splitAt z c), InIv x (cdom q') ∧ q'.2 = (if x = z then c else q.2) := by
  have hsp := fun q (hq : q ∈ ps) => splitAt_spec z c q (h.pos q hq)
  refine ⟨⟨fun q' hq' => ?_, fun q' hq' => ?_, ?_, fun x hx => ?_, fun q' hq' x hx => ?_⟩, fun q hq x hx => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
    exact ((hsp q hq).1 q' hq').1
  · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
    have := ((hsp q hq).1 q' hq').2.2
    have := h.dom_le q hq
    omega
  · refine List.pairwise_flatMap.mpr ⟨fun q hq => (hsp q hq).2.1, ?_⟩
    refine h.dom_disj.imp_of_mem fun {a b} ha hb hab => ?_
    intro a' ha' b' hb' y hy
    have h1 := ((hsp a ha).1 a' ha').2
    have h2 := ((hsp b hb).1 b' hb').2
    simp only [inIv_cdom] at hy
    exact hab y ⟨inIv_cdom.mpr ⟨by omega, by omega⟩, inIv_cdom.mpr ⟨by omega, by omega⟩⟩
  · obtain ⟨q, hq, hxq⟩ := h.cover x hx
    obtain ⟨q', hq', hxq', -⟩ := (hsp q hq).2.2.1 x hxq
    exact ⟨q', List.mem_flatMap.mpr ⟨q, hq, hq'⟩, hxq'⟩
  · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
    have hx' : InIv x (cdom q) := by
      have := ((hsp q hq).1 q' hq').2
      simp only [inIv_cdom] at hx ⊢
      omega
    rw [(hsp q hq).2.2.2 q' hq' x hx]
    exact h.agree q hq x hx'
  · obtain ⟨q', hq', hxq', hc⟩ := (hsp q hq).2.2.1 x hx
    exact ⟨q', List.mem_flatMap.mpr ⟨q, hq, hq'⟩, hxq', hc⟩

/-- **The codes set at a list of coordinates**, one after the other. -/
def overrideAll (zs : List (ℕ × B)) (ps : List (CPiece B)) : List (CPiece B) :=
  zs.foldl (fun acc zc => acc.flatMap (splitAt zc.1 zc.2)) ps

/-- **Setting codes at coordinates keeps a tiling**: a coordinate gets the code of its last occurrence in the list,
every other coordinate keeps its code. -/
theorem tiling_overrideAll {M : ℕ} {F : ℕ → ℕ} :
    ∀ (zs : List (ℕ × B)) {ps : List (CPiece B)}, Tiling M F ps →
      Tiling M F (overrideAll zs ps) ∧
        ∀ q ∈ ps, ∀ x, InIv x (cdom q) → ∃ q' ∈ overrideAll zs ps, InIv x (cdom q') ∧
          q'.2 = (((zs.filter fun zc => zc.1 = x).getLast?).map Prod.snd).getD q.2
  | [], ps, h => ⟨h, fun q hq x hx => ⟨q, hq, hx, rfl⟩⟩
  | zc :: zs, ps, h => by
      obtain ⟨h1, h2⟩ := tiling_splitAll h zc.1 zc.2
      obtain ⟨h3, h4⟩ := tiling_overrideAll zs h1
      refine ⟨h3, fun q hq x hx => ?_⟩
      obtain ⟨q₁, hq₁, hx₁, hc₁⟩ := h2 q hq x hx
      obtain ⟨q₂, hq₂, hx₂, hc₂⟩ := h4 q₁ hq₁ x hx₁
      refine ⟨q₂, hq₂, hx₂, ?_⟩
      rw [hc₂, hc₁]
      by_cases hz : zc.1 = x
      · have hf : (zc :: zs).filter (fun zc => decide (zc.1 = x)) = zc :: zs.filter (fun zc => decide (zc.1 = x)) := by
          simp [hz]
        rw [hf, ite_eq_left hz.symm]
        cases hl : (zs.filter fun zc => decide (zc.1 = x)).getLast? with
        | none => simp [List.getLast?_cons, hl]
        | some w => simp [List.getLast?_cons, hl]
      · have hf : (zc :: zs).filter (fun zc => decide (zc.1 = x)) = zs.filter (fun zc => decide (zc.1 = x)) := by
          simp [hz]
        rw [hf, ite_eq_right (fun h => hz h.symm)]

/-! ## Tilings of a range and the gaps there -/

/-- **Coded pieces tiling the range `[lo, hi)`** for a map `F`: positive domains inside the range, pairwise disjoint and
covering it, each piece sending a coordinate of its domain to its image under `F`. -/
structure TilingOn (lo hi : ℕ) (F : ℕ → ℕ) (ps : List (CPiece B)) : Prop where
  pos : ∀ q ∈ ps, 0 < q.1.2.2.1
  dom_in : ∀ q ∈ ps, lo ≤ q.1.1 ∧ q.1.1 + q.1.2.2.1 ≤ hi
  dom_disj : ps.Pairwise fun q q' => ∀ y, ¬ (InIv y (cdom q) ∧ InIv y (cdom q'))
  cover : ∀ x, lo ≤ x → x < hi → ∃ q ∈ ps, InIv x (cdom q)
  agree : ∀ q ∈ ps, ∀ x, InIv x (cdom q) → pieceAt x q.1 = some (F x)

/-- **Tilings of `[0, m)` and `[m, M)` together tile `[0, M)`.** -/
theorem tiling_of_on {m M : ℕ} {F : ℕ → ℕ} {ps₁ ps₂ : List (CPiece B)} (hm : m ≤ M) (h₁ : TilingOn 0 m F ps₁)
    (h₂ : TilingOn m M F ps₂) : Tiling M F (ps₁ ++ ps₂) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, ?_, fun x hx => ?_, fun q hq x hx => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact h₁.pos q hq
    · exact h₂.pos q hq
  · rcases List.mem_append.mp hq with hq | hq
    · have := (h₁.dom_in q hq).2; omega
    · exact (h₂.dom_in q hq).2
  · refine List.pairwise_append.mpr ⟨h₁.dom_disj, h₂.dom_disj, fun q hq q' hq' y hy => ?_⟩
    have := (h₁.dom_in q hq).2
    have := (h₂.dom_in q' hq').1
    have := inIv_cdom.mp hy.1
    have := inIv_cdom.mp hy.2
    omega
  · by_cases hxm : x < m
    · obtain ⟨q, hq, hxq⟩ := h₁.cover x (Nat.zero_le _) hxm
      exact ⟨q, List.mem_append_left _ hq, hxq⟩
    · obtain ⟨q, hq, hxq⟩ := h₂.cover x (by omega) hx
      exact ⟨q, List.mem_append_right _ hq, hxq⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact h₁.agree q hq x hx
    · exact h₂.agree q hq x hx

/-- **The gaps of coded pieces inside `[lo, hi)`**, each sent by the slope-one map `tgt`, with the code `c`. -/
def gapPiecesOn (lo hi : ℕ) (tgt : ℕ → ℕ) (c : B) (ps : List (CPiece B)) : List (CPiece B) :=
  (gapsFrom hi lo (sortKey Prod.fst (ps.map cdom))).map fun g => ((g.1, tgt g.1, g.2, false), c)

/-- **Coded pieces of a range completed by the gaps.** -/
def withGapsOn (lo hi : ℕ) (tgt : ℕ → ℕ) (c : B) (ps : List (CPiece B)) : List (CPiece B) :=
  ps ++ gapPiecesOn lo hi tgt c ps

/-- The facts of the gaps of disjoint coded pieces inside `[lo, hi)`. -/
theorem gapPiecesOn_spec {lo hi : ℕ} {tgt : ℕ → ℕ} {c : B} {ps : List (CPiece B)} (hpos : ∀ q ∈ ps, 0 < q.1.2.2.1)
    (hin : ∀ q ∈ ps, lo ≤ q.1.1 ∧ q.1.1 + q.1.2.2.1 ≤ hi)
    (hdisj : ps.Pairwise fun q q' => ∀ y, ¬ (InIv y (cdom q) ∧ InIv y (cdom q'))) :
    (∀ g ∈ gapPiecesOn lo hi tgt c ps, 0 < g.1.2.2.1 ∧ lo ≤ g.1.1 ∧ g.1.1 + g.1.2.2.1 ≤ hi ∧
        g.1.2.1 = tgt g.1.1 ∧ g.1.2.2.2 = false ∧ g.2 = c) ∧
      (gapPiecesOn lo hi tgt c ps).Pairwise (fun q q' => ∀ y, ¬ (InIv y (cdom q) ∧ InIv y (cdom q'))) ∧
      ∀ y, lo ≤ y → y < hi → ((∃ g ∈ gapPiecesOn lo hi tgt c ps, InIv y (cdom g)) ↔ ¬ ∃ q ∈ ps, InIv y (cdom q)) := by
  set ds := ps.map cdom with hds
  set iv := sortKey Prod.fst ds with hiv
  have hperm : iv.Perm ds := sortKey_perm _ _
  have hmem : ∀ d, d ∈ iv ↔ ∃ q ∈ ps, cdom q = d := by
    intro d; rw [hperm.mem_iff, hds, List.mem_map]
  have hposI : ∀ d ∈ iv, 0 < d.2 := by
    intro d hd; obtain ⟨q, hq, rfl⟩ := (hmem d).mp hd; exact hpos q hq
  have hdisjD : ds.Pairwise fun p q => ∀ y, ¬ (InIv y p ∧ InIv y q) := by
    rw [hds, List.pairwise_map]; exact hdisj
  have hdisjI : iv.Pairwise fun p q => ∀ y, ¬ (InIv y p ∧ InIv y q) :=
    (hperm.pairwise_iff (fun {a b} hab y hy => hab y ⟨hy.2, hy.1⟩)).mpr hdisjD
  have hsortI : iv.Pairwise fun p q => p.1 ≤ q.1 := sortKey_sorted _ _
  have hsep : iv.Pairwise fun p q => p.1 + p.2 ≤ q.1 := by
    refine List.Pairwise.imp_of_mem ?_ (hsortI.and hdisjI)
    intro a b ha hb ⟨h1, h2⟩
    by_contra hlt
    exact h2 b.1 ⟨⟨h1, by omega⟩, ⟨le_rfl, by have := hposI b hb; omega⟩⟩
  obtain ⟨g1, g2, g3⟩ := gapsFrom_spec hi lo iv hsep (fun d hd => by
    obtain ⟨q, hq, rfl⟩ := (hmem d).mp hd
    exact hin q hq)
  refine ⟨fun g hg => ?_, ?_, fun y hy1 hy2 => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
    exact ⟨(g1 d hd).1, (g1 d hd).2.1, (g1 d hd).2.2, rfl, rfl, rfl⟩
  · rw [gapPiecesOn, List.pairwise_map]
    refine g2.imp fun {a b} hab y hy => ?_
    simp only [inIv_cdom] at hy
    omega
  · have e1 : (∃ g ∈ gapPiecesOn lo hi tgt c ps, InIv y (cdom g)) ↔ ∃ d ∈ gapsFrom hi lo iv, InIv y d := by
      constructor
      · rintro ⟨g, hg, hyg⟩
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
        exact ⟨d, hd, hyg⟩
      · rintro ⟨d, hd, hyd⟩
        exact ⟨_, List.mem_map.mpr ⟨d, hd, rfl⟩, hyd⟩
    rw [e1, g3 y hy1 hy2]
    constructor
    · intro hno ⟨q, hq, hyq⟩
      exact hno ⟨cdom q, (hmem _).mpr ⟨q, hq, rfl⟩, hyq⟩
    · intro hno ⟨d, hd, hyd⟩
      obtain ⟨q, hq, rfl⟩ := (hmem d).mp hd
      exact hno ⟨q, hq, hyd⟩

/-- **Pieces of a range agreeing with `F` where they are defined, `F` a slope-one map `tgt` elsewhere, tile the range
with the gaps.** -/
theorem tilingOn_withGapsOn {lo hi : ℕ} {F tgt : ℕ → ℕ} {c : B} {ps : List (CPiece B)}
    (hpos : ∀ q ∈ ps, 0 < q.1.2.2.1) (hin : ∀ q ∈ ps, lo ≤ q.1.1 ∧ q.1.1 + q.1.2.2.1 ≤ hi)
    (hdisj : ps.Pairwise fun q q' => ∀ y, ¬ (InIv y (cdom q) ∧ InIv y (cdom q')))
    (hagree : ∀ q ∈ ps, ∀ x, InIv x (cdom q) → pieceAt x q.1 = some (F x))
    (hgap : ∀ x, lo ≤ x → x < hi → (¬ ∃ q ∈ ps, InIv x (cdom q)) → F x = tgt x)
    (htgt : ∀ x y, lo ≤ x → x ≤ y → tgt y = tgt x + (y - x)) :
    TilingOn lo hi F (withGapsOn lo hi tgt c ps) := by
  obtain ⟨g1, g2, g3⟩ := gapPiecesOn_spec (tgt := tgt) (c := c) hpos hin hdisj
  refine ⟨fun q hq => ?_, fun q hq => ?_, ?_, fun x hx1 hx2 => ?_, fun q hq x hx => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hpos q hq
    · exact (g1 q hq).1
  · rcases List.mem_append.mp hq with hq | hq
    · exact hin q hq
    · exact ⟨(g1 q hq).2.1, (g1 q hq).2.2.1⟩
  · refine List.pairwise_append.mpr ⟨hdisj, g2, fun q hq g hg y hy => ?_⟩
    have hy1 := (g1 g hg).2.1
    have hy2 := (g1 g hg).2.2.1
    have := inIv_cdom.mp hy.2
    exact (g3 y (by omega) (by omega)).mp ⟨g, hg, hy.2⟩ ⟨q, hq, hy.1⟩
  · by_cases hcov : ∃ q ∈ ps, InIv x (cdom q)
    · obtain ⟨q, hq, hxq⟩ := hcov
      exact ⟨q, List.mem_append_left _ hq, hxq⟩
    · obtain ⟨g, hg, hxg⟩ := (g3 x hx1 hx2).mpr hcov
      exact ⟨g, List.mem_append_right _ hg, hxg⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hagree q hq x hx
    · obtain ⟨-, glo, ghi, gimg, grev, -⟩ := g1 q hq
      have hx' := inIv_cdom.mp hx
      have hnot : ¬ ∃ q' ∈ ps, InIv x (cdom q') := (g3 x (by omega) (by omega)).mp ⟨q, hq, hx⟩
      rw [pieceAt_eq_of_inIv hx', grev, gimg, hgap x (by omega) (by omega) hnot, htgt q.1.1 x glo hx'.1]
      simp

/-! ## Removing intervals from the domains -/

/-- The part of a coded piece before a coordinate of its domain. -/
def partBefore (z : ℕ) (q : CPiece B) : CPiece B :=
  ((q.1.1, if q.1.2.2.2 then q.1.2.1 + q.1.2.2.1 - (z - q.1.1) else q.1.2.1, z - q.1.1, q.1.2.2.2), q.2)

/-- The part of a coded piece from a coordinate of its domain on. -/
def partFrom (z : ℕ) (q : CPiece B) : CPiece B :=
  ((z, if q.1.2.2.2 then q.1.2.1 else q.1.2.1 + (z - q.1.1), q.1.1 + q.1.2.2.1 - z, q.1.2.2.2), q.2)

/-- The part of a coded piece before `z` agrees with the piece on its domain. -/
theorem pieceAt_partBefore {z x : ℕ} {q : CPiece B} (hz : z ≤ q.1.1 + q.1.2.2.1)
    (hx : InIv x (cdom (partBefore z q))) : pieceAt x (partBefore z q).1 = pieceAt x q.1 := by
  obtain ⟨⟨d, i, l, r⟩, cq⟩ := q
  simp only [partBefore, inIv_cdom] at hx hz ⊢
  rw [pieceAt_eq_of_inIv (p := (d, _, _, r)) (by simp only; omega), pieceAt_eq_of_inIv (p := (d, i, l, r))
    (by simp only; omega)]
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]; omega

/-- The part of a coded piece from `z` on agrees with the piece on its domain. -/
theorem pieceAt_partFrom {z x : ℕ} {q : CPiece B} (hz : q.1.1 ≤ z) (hx : InIv x (cdom (partFrom z q))) :
    pieceAt x (partFrom z q).1 = pieceAt x q.1 := by
  obtain ⟨⟨d, i, l, r⟩, cq⟩ := q
  simp only [partFrom, inIv_cdom] at hx hz ⊢
  rw [pieceAt_eq_of_inIv (p := (z, _, _, r)) (by simp only; omega), pieceAt_eq_of_inIv (p := (d, i, l, r))
    (by simp only; omega)]
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] <;> omega

/-- **A coded piece with an interval `(start, length)` removed from its domain**: the parts before and after it. -/
def cutOutIv (dv : ℕ × ℕ) (q : CPiece B) : List (CPiece B) :=
  if dv.1 + dv.2 ≤ q.1.1 ∨ q.1.1 + q.1.2.2.1 ≤ dv.1 ∨ dv.2 = 0 then [q]
  else (if q.1.1 < dv.1 then [partBefore dv.1 q] else []) ++
    (if dv.1 + dv.2 < q.1.1 + q.1.2.2.1 then [partFrom (dv.1 + dv.2) q] else [])

/-- The parts of a piece with an interval removed: positive, inside its domain and outside the interval, disjoint,
covering the rest of the domain, agreeing with the piece, with its code. -/
theorem cutOutIv_spec (dv : ℕ × ℕ) (q : CPiece B) (hq : 0 < q.1.2.2.1) :
    (∀ q' ∈ cutOutIv dv q, 0 < q'.1.2.2.1 ∧ q.1.1 ≤ q'.1.1 ∧ q'.1.1 + q'.1.2.2.1 ≤ q.1.1 + q.1.2.2.1 ∧
        (∀ y, InIv y (cdom q') → ¬ InIv y dv) ∧ q'.2 = q.2) ∧
      (cutOutIv dv q).Pairwise (fun a b => ∀ y, ¬ (InIv y (cdom a) ∧ InIv y (cdom b))) ∧
      (∀ x, InIv x (cdom q) → ¬ InIv x dv → ∃ q' ∈ cutOutIv dv q, InIv x (cdom q')) ∧
      (∀ q' ∈ cutOutIv dv q, ∀ x, InIv x (cdom q') → pieceAt x q'.1 = pieceAt x q.1) := by
  by_cases hd : dv.1 + dv.2 ≤ q.1.1 ∨ q.1.1 + q.1.2.2.1 ≤ dv.1 ∨ dv.2 = 0
  · have hc : cutOutIv dv q = [q] := by unfold cutOutIv; rw [ite_eq_left hd]
    rw [hc]
    refine ⟨fun q' hq' => ?_, List.pairwise_singleton _ _, fun x hx _ => ⟨q, List.mem_singleton_self _, hx⟩,
      fun q' hq' x _ => by rw [List.mem_singleton.mp hq']⟩
    rw [List.mem_singleton.mp hq']
    refine ⟨hq, le_rfl, le_rfl, fun y hy hyd => ?_, rfl⟩
    have := inIv_cdom.mp hy
    simp only [InIv] at hyd
    omega
  · have hc : cutOutIv dv q = (if q.1.1 < dv.1 then [partBefore dv.1 q] else []) ++
        (if dv.1 + dv.2 < q.1.1 + q.1.2.2.1 then [partFrom (dv.1 + dv.2) q] else []) := by
      unfold cutOutIv; rw [ite_eq_right hd]
    rw [hc]
    have hmem : ∀ q', q' ∈ (if q.1.1 < dv.1 then [partBefore dv.1 q] else []) ++
        (if dv.1 + dv.2 < q.1.1 + q.1.2.2.1 then [partFrom (dv.1 + dv.2) q] else []) ↔
        (q.1.1 < dv.1 ∧ q' = partBefore dv.1 q) ∨
          (dv.1 + dv.2 < q.1.1 + q.1.2.2.1 ∧ q' = partFrom (dv.1 + dv.2) q) := by
      intro q'
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
    refine ⟨fun q' hq' => ?_, ?_, fun x hx hxd => ?_, fun q' hq' x hx => ?_⟩
    · rcases (hmem q').mp hq' with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
      · refine ⟨by simp only [partBefore]; omega, by simp only [partBefore]; omega,
          by simp only [partBefore]; omega, fun y hy hyd => ?_, rfl⟩
        simp only [inIv_cdom, partBefore] at hy
        simp only [InIv] at hyd
        omega
      · refine ⟨by simp only [partFrom]; omega, by simp only [partFrom]; omega,
          by simp only [partFrom]; omega, fun y hy hyd => ?_, rfl⟩
        simp only [inIv_cdom, partFrom] at hy
        simp only [InIv] at hyd
        omega
    · rw [List.pairwise_append]
      refine ⟨by split_ifs <;> simp, by split_ifs <;> simp, fun a ha b hb y hy => ?_⟩
      rw [List.mem_ite_nil_right, List.mem_singleton] at ha hb
      obtain ⟨-, rfl⟩ := ha
      obtain ⟨-, rfl⟩ := hb
      simp only [inIv_cdom, partBefore, partFrom] at hy
      omega
    · have hx' := inIv_cdom.mp hx
      simp only [InIv] at hxd
      by_cases hlt : x < dv.1
      · exact ⟨partBefore dv.1 q, (hmem _).mpr (Or.inl ⟨by omega, rfl⟩),
          by simp only [inIv_cdom, partBefore]; omega⟩
      · exact ⟨partFrom (dv.1 + dv.2) q, (hmem _).mpr (Or.inr ⟨by omega, rfl⟩),
          by simp only [inIv_cdom, partFrom]; omega⟩
    · rcases (hmem q').mp hq' with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
      · exact pieceAt_partBefore (by omega) hx
      · exact pieceAt_partFrom (by omega) hx

/-- **Coded pieces with disjoint positive domains covering exactly a set `D`, agreeing with `F`.** -/
structure PieceSet (D : ℕ → Prop) (F : ℕ → ℕ) (ps : List (CPiece B)) : Prop where
  pos : ∀ q ∈ ps, 0 < q.1.2.2.1
  dom_disj : ps.Pairwise fun q q' => ∀ y, ¬ (InIv y (cdom q) ∧ InIv y (cdom q'))
  cover : ∀ x, (∃ q ∈ ps, InIv x (cdom q)) ↔ D x
  agree : ∀ q ∈ ps, ∀ x, InIv x (cdom q) → pieceAt x q.1 = some (F x)

/-- **Intervals removed from the domains of coded pieces**, one after the other. -/
def cutAllIv (ds : List (ℕ × ℕ)) (ps : List (CPiece B)) : List (CPiece B) :=
  ds.foldl (fun acc dv => acc.flatMap (cutOutIv dv)) ps

/-- Cutting by no intervals leaves the pieces unchanged. -/
theorem cutAllIv_nil (ps : List (CPiece B)) : cutAllIv [] ps = ps := rfl

/-- Cutting pieces by the intervals `dv :: ds` cuts each piece by `dv` and then cuts the results by
    `ds`. -/
theorem cutAllIv_cons (dv : ℕ × ℕ) (ds : List (ℕ × ℕ)) (ps : List (CPiece B)) :
    cutAllIv (dv :: ds) ps = cutAllIv ds (ps.flatMap (cutOutIv dv)) := rfl

/-- Removing an interval keeps the facts of a piece set, the interval removed from the covered set, every remaining
piece inside a piece of the set and with its code. -/
theorem pieceSet_cutOutIv {D : ℕ → Prop} {F : ℕ → ℕ} {ps : List (CPiece B)} (h : PieceSet D F ps) (dv : ℕ × ℕ) :
    PieceSet (fun x => D x ∧ ¬ InIv x dv) F (ps.flatMap (cutOutIv dv)) ∧
      ∀ q' ∈ ps.flatMap (cutOutIv dv), ∃ q ∈ ps, q.1.1 ≤ q'.1.1 ∧ q'.1.1 + q'.1.2.2.1 ≤ q.1.1 + q.1.2.2.1 ∧
        q'.2 = q.2 := by
  have hsp := fun q (hq : q ∈ ps) => cutOutIv_spec dv q (h.pos q hq)
  refine ⟨⟨fun q' hq' => ?_, ?_, fun x => ?_, fun q' hq' x hx => ?_⟩, fun q' hq' => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
    exact ((hsp q hq).1 q' hq').1
  · refine List.pairwise_flatMap.mpr ⟨fun q hq => (hsp q hq).2.1, ?_⟩
    refine h.dom_disj.imp_of_mem fun {a b} ha hb hab => ?_
    intro a' ha' b' hb' y hy
    obtain ⟨-, h1, h1', -⟩ := (hsp a ha).1 a' ha'
    obtain ⟨-, h2, h2', -⟩ := (hsp b hb).1 b' hb'
    simp only [inIv_cdom] at hy
    exact hab y ⟨inIv_cdom.mpr ⟨by omega, by omega⟩, inIv_cdom.mpr ⟨by omega, by omega⟩⟩
  · constructor
    · rintro ⟨q', hq', hxq'⟩
      obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
      obtain ⟨-, h1, h1', hout, -⟩ := (hsp q hq).1 q' hq'
      refine ⟨(h.cover x).mp ⟨q, hq, ?_⟩, hout x hxq'⟩
      simp only [inIv_cdom] at hxq' ⊢
      omega
    · rintro ⟨hD, hxd⟩
      obtain ⟨q, hq, hxq⟩ := (h.cover x).mpr hD
      obtain ⟨q', hq', hxq'⟩ := (hsp q hq).2.2.1 x hxq hxd
      exact ⟨q', List.mem_flatMap.mpr ⟨q, hq, hq'⟩, hxq'⟩
  · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
    have hx' : InIv x (cdom q) := by
      obtain ⟨-, h1, h1', -⟩ := (hsp q hq).1 q' hq'
      simp only [inIv_cdom] at hx ⊢
      omega
    rw [(hsp q hq).2.2.2 q' hq' x hx]
    exact h.agree q hq x hx'
  · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
    obtain ⟨-, h1, h1', -, hc⟩ := (hsp q hq).1 q' hq'
    exact ⟨q, hq, h1, h1', hc⟩

/-- **Removing intervals keeps the facts of a piece set**, the intervals removed from the covered set, every remaining
piece inside a piece of the set and with its code. -/
theorem pieceSet_cutAllIv : ∀ (ds : List (ℕ × ℕ)) {D : ℕ → Prop} {F : ℕ → ℕ} {ps : List (CPiece B)},
    PieceSet D F ps →
      PieceSet (fun x => D x ∧ ∀ dv ∈ ds, ¬ InIv x dv) F (cutAllIv ds ps) ∧
        ∀ q' ∈ cutAllIv ds ps, ∃ q ∈ ps, q.1.1 ≤ q'.1.1 ∧ q'.1.1 + q'.1.2.2.1 ≤ q.1.1 + q.1.2.2.1 ∧ q'.2 = q.2
  | [], D, F, ps, h => by
      rw [cutAllIv_nil]
      refine ⟨⟨h.pos, h.dom_disj, fun x => ?_, h.agree⟩, fun q' hq' => ⟨q', hq', le_rfl, le_rfl, rfl⟩⟩
      rw [h.cover x]
      simp
  | dv :: ds, D, F, ps, h => by
      obtain ⟨h1, h1'⟩ := pieceSet_cutOutIv h dv
      obtain ⟨h2, h2'⟩ := pieceSet_cutAllIv ds h1
      rw [cutAllIv_cons]
      refine ⟨⟨h2.pos, h2.dom_disj, fun x => ?_, h2.agree⟩, fun q'' hq'' => ?_⟩
      · rw [h2.cover x]
        simp only [List.mem_cons, forall_eq_or_imp]
        tauto
      · obtain ⟨q', hq', a1, a2, a3⟩ := h2' q'' hq''
        obtain ⟨q, hq, b1, b2, b3⟩ := h1' q' hq'
        exact ⟨q, hq, by omega, by omega, a3.trans b3⟩

/-! ## Refining at boundary points -/

/-- A coded piece cut at a coordinate strictly inside its domain, into the parts before and from it. -/
def cutDomAt (z : ℕ) (q : CPiece B) : List (CPiece B) :=
  if q.1.1 < z ∧ z < q.1.1 + q.1.2.2.1 then [partBefore z q, partFrom z q] else [q]

/-- The coordinate of the domain of a piece from which its image lies on one side of the image coordinate `z`. -/
def imgSplitPoint (z : ℕ) (q : CPiece B) : ℕ :=
  if q.1.2.2.2 then q.1.1 + (q.1.2.1 + q.1.2.2.1 - z) else q.1.1 + (z - q.1.2.1)

/-- A coded piece cut where its image crosses a coordinate strictly inside it. -/
def cutImgAt (z : ℕ) (q : CPiece B) : List (CPiece B) :=
  if q.1.2.1 < z ∧ z < q.1.2.1 + q.1.2.2.1 then cutDomAt (imgSplitPoint z q) q else [q]

/-- **A piece inside another**: its domain and its image inside those of the other, the same code, the same values. -/
def SubPiece (q' q : CPiece B) : Prop :=
  0 < q'.1.2.2.1 ∧ q.1.1 ≤ q'.1.1 ∧ q'.1.1 + q'.1.2.2.1 ≤ q.1.1 + q.1.2.2.1 ∧ q.1.2.1 ≤ q'.1.2.1 ∧
    q'.1.2.1 + q'.1.2.2.1 ≤ q.1.2.1 + q.1.2.2.1 ∧ q'.2 = q.2 ∧
    ∀ x, InIv x (cdom q') → pieceAt x q'.1 = pieceAt x q.1

/-- The sub-piece relation is transitive. -/
theorem SubPiece.trans {q'' q' q : CPiece B} (h₁ : SubPiece q'' q') (h₂ : SubPiece q' q) : SubPiece q'' q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h₂
  refine ⟨a1, by omega, by omega, by omega, by omega, a6.trans b6, fun x hx => ?_⟩
  rw [a7 x hx, b7 x (inIv_cdom.mpr (by have := inIv_cdom.mp hx; omega))]

/-- Every coded piece of positive length is a sub-piece of itself. -/
theorem SubPiece.refl {q : CPiece B} (hq : 0 < q.1.2.2.1) : SubPiece q q :=
  ⟨hq, le_rfl, le_rfl, le_rfl, le_rfl, rfl, fun _ _ => rfl⟩

/-- The part of a coded piece before an interior point is a subpiece of it. -/
theorem subPiece_partBefore {z : ℕ} {q : CPiece B} (h1 : q.1.1 < z) (h2 : z ≤ q.1.1 + q.1.2.2.1) :
    SubPiece (partBefore z q) q := by
  obtain ⟨⟨d, i, l, r⟩, c⟩ := q
  simp only at h1 h2
  refine ⟨by simp only [partBefore]; omega, by simp only [partBefore]; omega, by simp only [partBefore]; omega,
    ?_, ?_, rfl, fun x hx => pieceAt_partBefore h2 hx⟩ <;> simp only [partBefore] at h1 h2 ⊢ <;> split_ifs <;> omega

/-- The part of a coded piece from an interior point on is a subpiece of it. -/
theorem subPiece_partFrom {z : ℕ} {q : CPiece B} (h1 : q.1.1 ≤ z) (h2 : z < q.1.1 + q.1.2.2.1) :
    SubPiece (partFrom z q) q := by
  obtain ⟨⟨d, i, l, r⟩, c⟩ := q
  simp only at h1 h2
  refine ⟨by simp only [partFrom]; omega, by simp only [partFrom]; omega, by simp only [partFrom]; omega,
    ?_, ?_, rfl, fun x hx => pieceAt_partFrom h1 hx⟩ <;> simp only [partFrom] at h1 h2 ⊢ <;> split_ifs <;> omega

/-- The parts of a piece cut in its domain at `z`: sub-pieces, disjoint, covering it, none with `z` strictly inside
its domain. -/
theorem cutDomAt_spec (z : ℕ) (q : CPiece B) (hq : 0 < q.1.2.2.1) :
    (∀ q' ∈ cutDomAt z q, SubPiece q' q ∧ ¬ (q'.1.1 < z ∧ z < q'.1.1 + q'.1.2.2.1)) ∧
      (cutDomAt z q).Pairwise (fun a b => ∀ y, ¬ (InIv y (cdom a) ∧ InIv y (cdom b))) ∧
      (∀ x, InIv x (cdom q) → ∃ q' ∈ cutDomAt z q, InIv x (cdom q')) := by
  by_cases hz : q.1.1 < z ∧ z < q.1.1 + q.1.2.2.1
  · have hc : cutDomAt z q = [partBefore z q, partFrom z q] := by unfold cutDomAt; rw [ite_eq_left hz]
    rw [hc]
    refine ⟨fun q' hq' => ?_, ?_, fun x hx => ?_⟩
    · rcases List.mem_pair.mp hq' with rfl | rfl
      · exact ⟨subPiece_partBefore hz.1 hz.2.le, by simp only [partBefore]; omega⟩
      · exact ⟨subPiece_partFrom hz.1.le hz.2, by simp only [partFrom]; omega⟩
    · refine List.pairwise_pair.mpr fun y hy => ?_
      simp only [inIv_cdom, partBefore, partFrom] at hy
      omega
    · have := inIv_cdom.mp hx
      by_cases hxz : x < z
      · exact ⟨partBefore z q, List.mem_cons_self, by simp only [inIv_cdom, partBefore]; omega⟩
      · exact ⟨partFrom z q, by simp, by simp only [inIv_cdom, partFrom]; omega⟩
  · have hc : cutDomAt z q = [q] := by unfold cutDomAt; rw [ite_eq_right hz]
    rw [hc]
    exact ⟨fun q' hq' => by rw [List.mem_singleton.mp hq']; exact ⟨SubPiece.refl hq, hz⟩,
      List.pairwise_singleton _ _, fun x hx => ⟨q, List.mem_singleton_self _, hx⟩⟩

/-- The parts of a piece cut where its image crosses `z`: sub-pieces, disjoint, covering it, none with `z` strictly
inside its image. -/
theorem cutImgAt_spec (z : ℕ) (q : CPiece B) (hq : 0 < q.1.2.2.1) :
    (∀ q' ∈ cutImgAt z q, SubPiece q' q ∧ ¬ (q'.1.2.1 < z ∧ z < q'.1.2.1 + q'.1.2.2.1)) ∧
      (cutImgAt z q).Pairwise (fun a b => ∀ y, ¬ (InIv y (cdom a) ∧ InIv y (cdom b))) ∧
      (∀ x, InIv x (cdom q) → ∃ q' ∈ cutImgAt z q, InIv x (cdom q')) := by
  by_cases hz : q.1.2.1 < z ∧ z < q.1.2.1 + q.1.2.2.1
  · have hc : cutImgAt z q = cutDomAt (imgSplitPoint z q) q := by unfold cutImgAt; rw [ite_eq_left hz]
    rw [hc]
    obtain ⟨⟨d, i, l, r⟩, c⟩ := q
    simp only at hz hq
    have hin : d < imgSplitPoint z ((d, i, l, r), c) ∧ imgSplitPoint z ((d, i, l, r), c) < d + l := by
      unfold imgSplitPoint; cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hc' : cutDomAt (imgSplitPoint z ((d, i, l, r), c)) ((d, i, l, r), c) =
        [partBefore (imgSplitPoint z ((d, i, l, r), c)) ((d, i, l, r), c),
          partFrom (imgSplitPoint z ((d, i, l, r), c)) ((d, i, l, r), c)] := by
      unfold cutDomAt; rw [ite_eq_left hin]
    obtain ⟨h1, h2, h3⟩ := cutDomAt_spec (imgSplitPoint z ((d, i, l, r), c)) ((d, i, l, r), c) hq
    refine ⟨fun q' hq' => ⟨(h1 q' hq').1, ?_⟩, h2, h3⟩
    rw [hc'] at hq'
    rcases List.mem_pair.mp hq' with rfl | rfl <;>
      simp only [partBefore, partFrom, imgSplitPoint] <;> cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      omega
  · have hc : cutImgAt z q = [q] := by unfold cutImgAt; rw [ite_eq_right hz]
    rw [hc]
    exact ⟨fun q' hq' => by rw [List.mem_singleton.mp hq']; exact ⟨SubPiece.refl hq, hz⟩,
      List.pairwise_singleton _ _, fun x hx => ⟨q, List.mem_singleton_self _, hx⟩⟩

/-- **Coded pieces refined at boundary points**: every piece cut where its domain or its image crosses each point. -/
def refineAll (zs : List ℕ) (ps : List (CPiece B)) : List (CPiece B) :=
  zs.foldl (fun acc z => (acc.flatMap (cutDomAt z)).flatMap (cutImgAt z)) ps

/-- Refining pieces at the cut points `z :: zs` cuts each piece's domain at `z`, then each
    resulting piece's image at `z`, and then refines the results at `zs`. -/
theorem refineAll_cons (z : ℕ) (zs : List ℕ) (ps : List (CPiece B)) :
    refineAll (z :: zs) ps = refineAll zs ((ps.flatMap (cutDomAt z)).flatMap (cutImgAt z)) := rfl

/-- One step of the refinement: the facts of a piece set kept, sub-pieces, the point outside every domain and image,
and every point already outside a piece kept outside its parts. -/
theorem refine_step {D : ℕ → Prop} {F : ℕ → ℕ} {ps : List (CPiece B)} (h : PieceSet D F ps) (z : ℕ) :
    PieceSet D F ((ps.flatMap (cutDomAt z)).flatMap (cutImgAt z)) ∧
      ∀ q' ∈ (ps.flatMap (cutDomAt z)).flatMap (cutImgAt z), ∃ q ∈ ps, SubPiece q' q ∧
        ¬ (q'.1.1 < z ∧ z < q'.1.1 + q'.1.2.2.1) ∧ ¬ (q'.1.2.1 < z ∧ z < q'.1.2.1 + q'.1.2.2.1) := by
  -- the domain cut
  have hd := fun q (hq : q ∈ ps) => cutDomAt_spec z q (h.pos q hq)
  set ps₁ := ps.flatMap (cutDomAt z) with hps₁
  have h₁ : PieceSet D F ps₁ := by
    refine ⟨fun q' hq' => ?_, ?_, fun x => ?_, fun q' hq' x hx => ?_⟩
    · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
      exact ((hd q hq).1 q' hq').1.1
    · refine List.pairwise_flatMap.mpr ⟨fun q hq => (hd q hq).2.1, ?_⟩
      refine h.dom_disj.imp_of_mem fun {a b} ha hb hab => ?_
      intro a' ha' b' hb' y hy
      obtain ⟨⟨-, a2, a3, -⟩, -⟩ := (hd a ha).1 a' ha'
      obtain ⟨⟨-, b2, b3, -⟩, -⟩ := (hd b hb).1 b' hb'
      simp only [inIv_cdom] at hy
      exact hab y ⟨inIv_cdom.mpr ⟨by omega, by omega⟩, inIv_cdom.mpr ⟨by omega, by omega⟩⟩
    · constructor
      · rintro ⟨q', hq', hxq'⟩
        obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
        obtain ⟨⟨-, a2, a3, -⟩, -⟩ := (hd q hq).1 q' hq'
        exact (h.cover x).mp ⟨q, hq, inIv_cdom.mpr (by have := inIv_cdom.mp hxq'; omega)⟩
      · intro hx
        obtain ⟨q, hq, hxq⟩ := (h.cover x).mpr hx
        obtain ⟨q', hq', hxq'⟩ := (hd q hq).2.2 x hxq
        exact ⟨q', List.mem_flatMap.mpr ⟨q, hq, hq'⟩, hxq'⟩
    · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
      obtain ⟨⟨-, a2, a3, -, -, -, a7⟩, -⟩ := (hd q hq).1 q' hq'
      rw [a7 x hx]
      exact h.agree q hq x (inIv_cdom.mpr (by have := inIv_cdom.mp hx; omega))
  -- the image cut
  have hi := fun q (hq : q ∈ ps₁) => cutImgAt_spec z q (h₁.pos q hq)
  refine ⟨⟨fun q' hq' => ?_, ?_, fun x => ?_, fun q' hq' x hx => ?_⟩, fun q'' hq'' => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
    exact ((hi q hq).1 q' hq').1.1
  · refine List.pairwise_flatMap.mpr ⟨fun q hq => (hi q hq).2.1, ?_⟩
    refine h₁.dom_disj.imp_of_mem fun {a b} ha hb hab => ?_
    intro a' ha' b' hb' y hy
    obtain ⟨⟨-, a2, a3, -⟩, -⟩ := (hi a ha).1 a' ha'
    obtain ⟨⟨-, b2, b3, -⟩, -⟩ := (hi b hb).1 b' hb'
    simp only [inIv_cdom] at hy
    exact hab y ⟨inIv_cdom.mpr ⟨by omega, by omega⟩, inIv_cdom.mpr ⟨by omega, by omega⟩⟩
  · constructor
    · rintro ⟨q', hq', hxq'⟩
      obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
      obtain ⟨⟨-, a2, a3, -⟩, -⟩ := (hi q hq).1 q' hq'
      exact (h₁.cover x).mp ⟨q, hq, inIv_cdom.mpr (by have := inIv_cdom.mp hxq'; omega)⟩
    · intro hx
      obtain ⟨q, hq, hxq⟩ := (h₁.cover x).mpr hx
      obtain ⟨q', hq', hxq'⟩ := (hi q hq).2.2 x hxq
      exact ⟨q', List.mem_flatMap.mpr ⟨q, hq, hq'⟩, hxq'⟩
  · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
    obtain ⟨⟨-, a2, a3, -, -, -, a7⟩, -⟩ := (hi q hq).1 q' hq'
    rw [a7 x hx]
    exact h₁.agree q hq x (inIv_cdom.mpr (by have := inIv_cdom.mp hx; omega))
  · obtain ⟨q', hq', hq''⟩ := List.mem_flatMap.mp hq''
    obtain ⟨q, hq, hq'₀⟩ := List.mem_flatMap.mp hq'
    obtain ⟨hs₁, hd₁⟩ := (hd q hq).1 q' hq'₀
    obtain ⟨hs₂, hi₂⟩ := (hi q' hq').1 q'' hq''
    have c2 := hs₂.2.1
    have c3 := hs₂.2.2.1
    exact ⟨q, hq, hs₂.trans hs₁, fun ⟨h1, h2⟩ => hd₁ ⟨by omega, by omega⟩, hi₂⟩

/-- **Refining at boundary points** keeps the facts of a piece set; every refined piece is inside a piece of the set,
and no point lies strictly inside the domain or the image of a refined piece. -/
theorem pieceSet_refineAll : ∀ (zs : List ℕ) {D : ℕ → Prop} {F : ℕ → ℕ} {ps : List (CPiece B)}, PieceSet D F ps →
    PieceSet D F (refineAll zs ps) ∧ ∀ q' ∈ refineAll zs ps, ∃ q ∈ ps, SubPiece q' q ∧
      ∀ z ∈ zs, ¬ (q'.1.1 < z ∧ z < q'.1.1 + q'.1.2.2.1) ∧ ¬ (q'.1.2.1 < z ∧ z < q'.1.2.1 + q'.1.2.2.1)
  | [], D, F, ps, h =>
      ⟨h, fun q' hq' => ⟨q', hq', SubPiece.refl (h.pos q' hq'), fun z hz => absurd hz List.not_mem_nil⟩⟩
  | z :: zs, D, F, ps, h => by
      obtain ⟨h₁, h₁'⟩ := refine_step h z
      obtain ⟨h₂, h₂'⟩ := pieceSet_refineAll zs h₁
      rw [refineAll_cons]
      refine ⟨h₂, fun q'' hq'' => ?_⟩
      obtain ⟨q', hq', hs₂, hz₂⟩ := h₂' q'' hq''
      obtain ⟨q, hq, hs₁, hd₁, hi₁⟩ := h₁' q' hq'
      refine ⟨q, hq, hs₂.trans hs₁, fun z' hz' => ?_⟩
      rcases List.mem_cons.mp hz' with rfl | hz'
      · have c2 := hs₂.2.1
        have c3 := hs₂.2.2.1
        have c4 := hs₂.2.2.2.1
        have c5 := hs₂.2.2.2.2.1
        exact ⟨fun ⟨h1, h2⟩ => hd₁ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => hi₁ ⟨by omega, by omega⟩⟩
      · exact hz₂ z' hz'

end SymPlGH.Algorithm.Bands
