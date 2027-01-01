module

public import SymPlGH.Paper.Section14RecordDenotes
public import SymPlGH.Decision.Even.Open.M2Region

/-!
# A cup placed in the content of a face of a record (proof of Theorem 14.10, `Clearing`)

When a root tree is made bare, its cups go into the white corners of the vertex, and the map of every white region
gains the cups read in it. On the record the cup is placed in the content of the face (`ENode.placeCup`), and the
legs of its two strings enter the reading of the face at the corner. This file shows that the match of a face of the
state with a face of the record (`FaceMatch`) survives one such insertion: the map of the state with the cup inserted
at the place of the new legs in its reading (`insertCup`) is the placed cup of the content, at every index list valid
for the letters of the new reading.

* `eq_of_perm_of_map_fst`: two lists of pairs with the same first components, without repetition, that are
  permutations of each other are equal.
* `rotate_insert_zip`: a block inserted into a cyclic list without repetition is inserted, at the same place, into
  every list of the same shape.
* `insertCup_eq_insertF`: the map with a cup inserted at its first new leg.
* `FaceMatch.placeCup`: the match of a face kept through the insertion of a cup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Lists of pairs -/

/-- **Lists of pairs determined by their first components**: two permutations of each other with the same first
components, without repetition, are equal. -/
theorem eq_of_perm_of_map_fst {α β : Type} {P Q : List (α × β)} (hp : P.Perm Q)
    (hf : P.map Prod.fst = Q.map Prod.fst) (hnd : (P.map Prod.fst).Nodup) : P = Q := by
  have hlen : P.length = Q.length := hp.length_eq
  apply List.ext_getElem hlen
  intro k hkP hkQ
  have hmem : P[k] ∈ Q := hp.subset (List.getElem_mem hkP)
  obtain ⟨m, hm, hmk⟩ := List.getElem_of_mem hmem
  have hndQ : (Q.map Prod.fst).Nodup := hf ▸ hnd
  have e1 : (Q.map Prod.fst)[m]'(by simpa using hm) = (Q.map Prod.fst)[k]'(by simpa using hkQ) := by
    simp only [List.getElem_map]
    rw [hmk]
    have := congrArg (fun l => l[k]?) hf
    simp only [List.getElem?_map, List.getElem?_eq_getElem hkP, List.getElem?_eq_getElem hkQ, Option.map_some,
      Option.some.injEq] at this
    exact this
  have hmk' : m = k := (List.Nodup.getElem_inj_iff hndQ).mp e1
  subst hmk'
  exact hmk.symm

/-- **A block inserted into a cyclic list without repetition is inserted alike into every list of its shape**: if
the rotation by `t'` of `A ++ B ++ C` is the rotation by `t` of `A ++ C` with `B` inserted after `q` entries, then the
same holds for every list `a ++ b ++ c` with the lengths of `A`, `B`, `C`. -/
theorem rotate_insert_zip {α β : Type} {A B C : List α} {a b c : List β} {t t' q : ℕ}
    (hnd : (A ++ B ++ C).Nodup) (ha : a.length = A.length) (hb : b.length = B.length) (hc : c.length = C.length)
    (h : (A ++ B ++ C).rotate t' = ((A ++ C).rotate t).take q ++ B ++ ((A ++ C).rotate t).drop q) :
    (a ++ b ++ c).rotate t' = ((a ++ c).rotate t).take q ++ b ++ ((a ++ c).rotate t).drop q := by
  set Z : List (α × β) := (A ++ B ++ C).zip (a ++ b ++ c) with hZ
  set Y : List (α × β) := (A ++ C).zip (a ++ c) with hY
  have hZs : Z = A.zip a ++ B.zip b ++ C.zip c := by
    rw [hZ, List.zip_append (by simp [ha, hb]), List.zip_append ha.symm]
  have hYs : Y = A.zip a ++ C.zip c := by rw [hY, List.zip_append ha.symm]
  have lZ : (A ++ B ++ C).length = (a ++ b ++ c).length := by simp [ha, hb, hc]
  have lY : (A ++ C).length = (a ++ c).length := by simp [ha, hc]
  have fZ : Z.map Prod.fst = A ++ B ++ C := List.map_fst_zip (le_of_eq lZ)
  have sZ : Z.map Prod.snd = a ++ b ++ c := List.map_snd_zip (le_of_eq lZ.symm)
  have fY : Y.map Prod.fst = A ++ C := List.map_fst_zip (le_of_eq lY)
  have sY : Y.map Prod.snd = a ++ c := List.map_snd_zip (le_of_eq lY.symm)
  have fB : (B.zip b).map Prod.fst = B := List.map_fst_zip (le_of_eq hb.symm)
  have sB : (B.zip b).map Prod.snd = b := List.map_snd_zip (le_of_eq hb)
  set P := Z.rotate t'
  set Q := (Y.rotate t).take q ++ B.zip b ++ (Y.rotate t).drop q
  have hPQ : P = Q := by
    apply eq_of_perm_of_map_fst
    · -- both are rearrangements of `Z`
      have h1 : P.Perm Z := List.rotate_perm Z t'
      have h2 : Q.Perm (Y.rotate t ++ B.zip b) := by
        have e : Q = (Y.rotate t).take q ++ (B.zip b ++ (Y.rotate t).drop q) := by simp [Q, List.append_assoc]
        rw [e]
        have := List.Perm.append_left ((Y.rotate t).take q)
          (List.perm_append_comm (l₁ := B.zip b) (l₂ := (Y.rotate t).drop q))
        refine this.trans ?_
        rw [← List.append_assoc, List.take_append_drop]
      have h3 : (Y.rotate t ++ B.zip b).Perm Z := by
        rw [hZs]
        refine (List.Perm.append_right _ (List.rotate_perm Y t)).trans ?_
        rw [hYs, List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      exact h1.trans (h2.trans h3).symm
    · simp only [P, Q, List.map_rotate, List.map_append, List.map_take, List.map_drop, fZ, fY, fB, h]
    · simp only [P, List.map_rotate, fZ]
      exact (List.nodup_rotate).mpr hnd
  have := congrArg (List.map Prod.snd) hPQ
  simp only [P, Q, List.map_rotate, List.map_append, List.map_take, List.map_drop, sZ, sY, sB] at this
  exact this

/-! ## The map with a cup inserted -/

/-- **The map with a cup inserted at its first new leg**: when the new legs are `N.take q ++ (y :: rest) ++ N.drop q`
and `y` is not among the first `q`, the inserted map is `insertF` at `q`. -/
theorem insertCup_eq_insertF (N : List ℕ) (q n : ℕ) (y : ℕ) (rest : List ℕ) (R : List ℕ → ℂ)
    (hy : y ∉ N.take q) :
    insertCup (some y) n (N.take q ++ (y :: rest) ++ N.drop q) R =
      SymPlGH.Decision.Even.PlaneMaps.insertF (N.take q).length (2 * n) R (cupLen n) := by
  have hmem : y ∈ N.take q ++ (y :: rest) ++ N.drop q := by simp
  have hidx : (N.take q ++ (y :: rest) ++ N.drop q).idxOf y = (N.take q).length := by
    rw [List.append_assoc, List.idxOf_append_of_notMem hy, List.cons_append, List.idxOf_cons_self]
    simp
  simp only [insertCup, hmem, ↓reduceIte, hidx]

/-- **The cup of a word, at an output with the empty input**, is the indicator of the cup of its length. -/
theorem cupOf_f (W : Word) (o : List ℕ) : (NVal.cupOf W).f o [] = cupLen W.length o := by
  simp [NVal.cupOf, cupLen]

/-- **The content with a placed cup**: the value of `insertOut i (cupOf W) x` at an output with the empty input. -/
theorem insertOut_cupOf_f (W : Word) (x : NVal) (i : ℕ) (o : List ℕ) :
    (NVal.insertOut i (NVal.cupOf W) x).f o [] =
      cupLen W.length ((o.drop i).take (2 * W.length)) * x.f (o.take i ++ o.drop (i + 2 * W.length)) [] := by
  simp only [NVal.insertOut, cupOf_f]
  have : (NVal.cupOf W).tgt.length = 2 * W.length := by
    simp [NVal.cupOf, WordNode.dualWord]; ring
  rw [this]

/-! ## Valid index lists -/

theorem valid_append_iff {dim : ℕ → ℕ} {w₂ : Word} :
    ∀ {w₁ : Word} {l : List ℕ}, Valid dim (w₁ ++ w₂) l ↔
      Valid dim w₁ (l.take w₁.length) ∧ Valid dim w₂ (l.drop w₁.length)
  | [], l => by simp [Valid]
  | x :: w, [] => by simp [Valid]
  | x :: w, i :: l => by
    have ih := @valid_append_iff dim w₂ w l
    simp only [Valid, List.cons_append, List.forall₂_cons, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons] at ih ⊢
    rw [ih, and_assoc]

theorem Valid.length_eq {dim : ℕ → ℕ} {w : Word} {l : List ℕ} (h : Valid dim w l) : l.length = w.length :=
  (List.Forall₂.length_eq h).symm

/-- An index list valid for a word with a block inserted gives, without the block, an index list valid for the
word. -/
theorem valid_remove {dim : ℕ → ℕ} {w₁ w₂ w₃ : Word} {l : List ℕ} (h : Valid dim (w₁ ++ w₂ ++ w₃) l) :
    Valid dim (w₁ ++ w₃) (l.take w₁.length ++ l.drop (w₁.length + w₂.length)) ∧
      l.length = w₁.length + w₂.length + w₃.length := by
  have hl : l.length = w₁.length + w₂.length + w₃.length := by
    have := h.length_eq; simp only [List.length_append] at this; omega
  obtain ⟨h12, h3⟩ := valid_append_iff.mp h
  obtain ⟨h1, -⟩ := valid_append_iff.mp h12
  simp only [List.length_append, List.take_take] at h1 h3
  rw [show min w₁.length (w₁.length + w₂.length) = w₁.length by omega] at h1
  have lt : (l.take w₁.length).length = w₁.length := by simp; omega
  refine ⟨valid_append_iff.mpr ⟨?_, ?_⟩, hl⟩
  · rw [List.take_left' lt]; exact h1
  · rw [List.drop_left' lt]; exact h3

/-! ## The match of a face through a placed cup -/

/-- **The match of a face survives a placed cup** (proof of Theorem 14.10, `Clearing`). Let the face `f` of the record
`r` match the face of the state with darts `ds`, map `R` and reading `reading`, and let the legs of its reading be
`A ++ C`. Let the face `f'` of the record `r'` have the same darts, its entries matched (`hent`), the legs of its
reading `A ++ B ++ C` without repetition, `B = y :: rest` of length twice that of the word `W`, and the content
`f'.2.2` the cup of `W` placed in the content of `f` after the letters of `A` (`hval`). Let the new reading of the
state be the old reading with `B` inserted after `q` entries, before which `y` is not read, and some rotation of the
new record reading. Then `f'` matches the face of the state with the map `insertCup (some y) |W|` of the new reading
over `R`. -/
theorem FaceMatch.placeCup {K : RecordKit} {r r' : Record} {nm nm' : Naming} {Dt : Type} {m : ℕ}
    {e : Dt ≃ Fin m} {entry entry' : Dt → Dt → List Item} {ltr : ℕ → Letter}
    {f f' : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R : List ℕ → ℂ} {reading reading' : List Item}
    (h : FaceMatch K r nm e entry ltr f ds R reading)
    {A C rest : List ℕ} {y : ℕ} {W : Word} {q : ℕ}
    (hL : readingLegs r.program nm (Record.faceReading f) = A ++ C)
    (hL' : readingLegs r'.program nm' (Record.faceReading f') = A ++ (y :: rest) ++ C)
    (hnd : (A ++ (y :: rest) ++ C).Nodup) (hB : (y :: rest).length = 2 * W.length)
    (hds : f'.1 = f.1)
    (hent : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      entry' ww.1 ww.2 = (readingLegs r'.program nm' its).map Sum.inl)
      ((dartsOf e f'.1).zip ((dartsOf e f'.1).rotate ((dartsOf e f'.1).length - 1))) f'.2.1)
    (hval : ∀ l, contentMap K r' f'.2.2 l =
      cupLen W.length ((l.drop A.length).take (2 * W.length)) *
        contentMap K r f.2.2 (l.take A.length ++ l.drop (A.length + 2 * W.length)))
    (hread : itemLegs reading' = (itemLegs reading).take q ++ (y :: rest) ++ (itemLegs reading).drop q)
    (hy : y ∉ (itemLegs reading).take q)
    (hrot : ∃ t', reading' = (((A ++ (y :: rest) ++ C)).map Sum.inl).rotate t') :
    FaceMatch K r' nm' e entry' ltr f' ds
      (insertCup (some y) W.length (itemLegs reading') R) reading' := by
  obtain ⟨-, j, t, hj, hrd, hR⟩ := h
  obtain ⟨t', ht'⟩ := hrot
  have hN : itemLegs reading = (A ++ C).rotate t := by
    rw [hrd, ← hL, ← List.map_rotate, itemLegs, List.filterMap_map]
    simp [Function.comp_def]
  have hN' : itemLegs reading' = (A ++ (y :: rest) ++ C).rotate t' := by
    rw [ht', ← List.map_rotate, itemLegs, List.filterMap_map]
    simp [Function.comp_def]
  refine ⟨hent, j, t', by rw [hds]; exact hj, by rw [hL']; exact ht', ?_⟩
  intro l hl
  rw [hL', List.map_append, List.map_append] at hl
  obtain ⟨hl₀, hlen⟩ := valid_remove hl
  have hlen' : l.length = A.length + (rest.length + 1) + C.length := by simpa using hlen
  have hl₀' : Valid K.A.dim (A.map ltr ++ C.map ltr) (l.take A.length ++ l.drop (A.length + (y :: rest).length)) := by
    simpa using hl₀
  have hBl : (y :: rest).length = 2 * W.length := hB
  -- the shape of `l`
  set a := l.take A.length
  set b := (l.drop A.length).take (y :: rest).length
  set c := l.drop (A.length + (y :: rest).length)
  have hl3 : l = a ++ b ++ c := by
    simp only [a, b, c]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have la : a.length = A.length := by simp only [a, List.length_take]; omega
  have lb : b.length = (y :: rest).length := by
    simp only [b, List.length_take, List.length_drop, List.length_cons]; omega
  have lc : c.length = C.length := by simp only [c, List.length_drop, List.length_cons]; omega
  have hrot' := rotate_insert_zip (a := a) (b := b) (c := c) (t := t) (t' := t') (q := q) hnd la lb lc
    (by rw [← hN', hread, hN])
  rw [hread, insertCup_eq_insertF _ q W.length y rest R hy]
  conv_lhs => rw [hl3, hrot']
  have hq : ((itemLegs reading).take q).length = ((a ++ c).rotate t |>.take q).length := by
    rw [hN]; simp [la, lc]
  rw [hq, SymPlGH.Decision.Even.PlaneMaps.insertF_apply _ _ _ _ _ rfl (by rw [lb, hBl])]
  rw [List.take_append_drop, hval]
  have hac : a ++ c = l.take A.length ++ l.drop (A.length + 2 * W.length) := by simp only [a, c, hBl]
  rw [← hac]
  have hv : Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f)).map ltr) (a ++ c) := by
    rw [hL, List.map_append]
    simpa only [a, c] using hl₀'
  rw [hR (a ++ c) hv]
  simp only [b, hBl]
  ring

end SymPlGH.Paper.Section14Record
