module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemo

/-!
# The read cups and caps of segment lists, by the keys of their segments

Lemma 14.37 (each segment refers to a ribbon interval forward or in reversed dual order; a handle of a
decorated word is computed with memoisation by node, orientation, finite gate data and the accumulated member of `G`).

A port word is a list of stored segments, each the decorated word of a node of the program under its own accumulated
member: a key `(j, b, g)`, the node `j` read in the orientation `b` under the member `g`. The slots of the read cup of
the word are the segments under their members, then their genuine duals in the reverse order (`cupSegs`); those of the
read cap are the duals in the reverse order, then the segments (`capSegs`). The read cup of the word is the keyed read
cup of its only segment, or the split step of the keyed read cup of its first segment around the read cup of the rest
(`readCupsM`); the read cap is the keyed read cap of its only segment, or the split step of the keyed read cap of its
first segment inside the read cap of the rest (`readCapsM`). One memo key is read per segment. The specifications
(`readCupsC_rep`, `readCapsC_rep`) are those of the split steps `readCupStep`, `readCapStep` at the slots of the keys.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter Word WordProgram OExpr Forced
  readCup readCap dualLetter portWordAt cupRep capRep eraseDecorated)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Segment lists -/

section Segs

variable {G : Type}

/-- **The concatenation of a list of selections**, nested to the right and closed by the empty word. -/
def DecoSel.catAll : List (DecoSel R G) → DecoSel R G
  | [] => .lit []
  | x :: xs => .cat x (DecoSel.catAll xs)

/-- **The references of a selection**, in order. -/
def DecoSel.refs : DecoSel R G → List (ℕ × G × Bool)
  | .lit _ => []
  | .ref i g b => [(i, g, b)]
  | .cat x y => DecoSel.refs x ++ DecoSel.refs y
  | .dupRef _ _ _ _ => []

/-- Concatenating references gives the list of the references. -/
theorem DecoSel.refs_catAll_ref : ∀ rs : List (ℕ × G × Bool),
    (DecoSel.catAll (R := R) (rs.map fun r => DecoSel.ref r.1 r.2.1 r.2.2)).refs = rs
  | [] => rfl
  | r :: rs => by simp [DecoSel.catAll, DecoSel.refs, DecoSel.refs_catAll_ref rs]

/-- Relabelling commutes with concatenating selections. -/
theorem DecoSel.map_catAll {G' : Type} (f : G → G') : ∀ xs : List (DecoSel R G),
    (DecoSel.catAll xs).map f = DecoSel.catAll (xs.map (DecoSel.map f))
  | [] => rfl
  | x :: xs => by simp only [DecoSel.catAll, DecoSel.map, List.map_cons, DecoSel.map_catAll f xs]

/-- **The slots of the read cup of a list of segments** (for Lemma 9.17): every segment `(j, b, g)`
under its member, then
the genuine duals of the segments in the reverse order. -/
def cupSegs (ks : List (ℕ × Bool × G)) : DecoSel R G :=
  DecoSel.catAll ((ks.map fun k => DecoSel.ref k.1 k.2.2 (!k.2.1)) ++
    (ks.reverse.map fun k => DecoSel.ref k.1 k.2.2 k.2.1))

/-- **The slots of the read cap of a list of segments** (for Lemma 9.17): the genuine duals of the
segments in the reverse
order, then the segments, each under its member. -/
def capSegs (ks : List (ℕ × Bool × G)) : DecoSel R G :=
  DecoSel.catAll ((ks.reverse.map fun k => DecoSel.ref k.1 k.2.2 k.2.1) ++
    (ks.map fun k => DecoSel.ref k.1 k.2.2 (!k.2.1)))

/-- **The word of a list of segments**: the port words of their nodes in their orientations. -/
def segWord (P : DecoProgram) (ks : List (ℕ × Bool × G)) : Word :=
  (ks.map fun k => pw (eraseDecorated P) k.1 k.2.1).flatten

/-- The keys of the segments of the slots of a read cup: the first half of the references. -/
def cupSegKeys (σ : DecoSel R G) : List (ℕ × Bool × G) :=
  (σ.refs.take (σ.refs.length / 2)).map fun r => (r.1, !r.2.2, r.2.1)

/-- The keys of the segments of the slots of a read cap: the second half of the references. -/
def capSegKeys (σ : DecoSel R G) : List (ℕ × Bool × G) :=
  (σ.refs.drop (σ.refs.length / 2)).map fun r => (r.1, !r.2.2, r.2.1)

/-- The references of the cup segments are the keys with flipped flag, followed by the reversed
    keys. -/
theorem refs_cupSegs (ks : List (ℕ × Bool × G)) :
    (cupSegs (R := R) ks).refs =
      (ks.map fun k => (k.1, k.2.2, !k.2.1)) ++ (ks.reverse.map fun k => (k.1, k.2.2, k.2.1)) := by
  have e : cupSegs (R := R) ks = DecoSel.catAll (((ks.map fun k => (k.1, k.2.2, !k.2.1)) ++
      (ks.reverse.map fun k => (k.1, k.2.2, k.2.1))).map fun r => DecoSel.ref r.1 r.2.1 r.2.2) := by
    simp only [cupSegs, List.map_append, List.map_map, Function.comp_def]
  rw [e, DecoSel.refs_catAll_ref]

/-- The references of the cap segments are the reversed keys, followed by the keys with flipped
    flag. -/
theorem refs_capSegs (ks : List (ℕ × Bool × G)) :
    (capSegs (R := R) ks).refs =
      (ks.reverse.map fun k => (k.1, k.2.2, k.2.1)) ++ (ks.map fun k => (k.1, k.2.2, !k.2.1)) := by
  have e : capSegs (R := R) ks = DecoSel.catAll (((ks.reverse.map fun k => (k.1, k.2.2, k.2.1)) ++
      (ks.map fun k => (k.1, k.2.2, !k.2.1))).map fun r => DecoSel.ref r.1 r.2.1 r.2.2) := by
    simp only [capSegs, List.map_append, List.map_map, Function.comp_def]
  rw [e, DecoSel.refs_catAll_ref]

/-- The keys of the slots of the read cup of a list of segments are its segments. -/
theorem cupSegKeys_cupSegs (ks : List (ℕ × Bool × G)) : cupSegKeys (cupSegs (R := R) ks) = ks := by
  rw [cupSegKeys, refs_cupSegs]
  have hl : ((ks.map fun k => (k.1, k.2.2, !k.2.1)) ++ (ks.reverse.map fun k => (k.1, k.2.2, k.2.1))).length / 2 =
      (ks.map fun k => (k.1, k.2.2, !k.2.1)).length := by
    simp only [List.length_append, List.length_map, List.length_reverse]
    omega
  rw [hl, List.take_left' rfl]
  simp [Function.comp_def]

/-- The keys of the slots of the read cap of a list of segments are its segments. -/
theorem capSegKeys_capSegs (ks : List (ℕ × Bool × G)) : capSegKeys (capSegs (R := R) ks) = ks := by
  rw [capSegKeys, refs_capSegs]
  have hl : ((ks.reverse.map fun k => (k.1, k.2.2, k.2.1)) ++ (ks.map fun k => (k.1, k.2.2, !k.2.1))).length / 2 =
      (ks.reverse.map fun k => (k.1, k.2.2, k.2.1)).length := by
    simp only [List.length_append, List.length_map, List.length_reverse]
    omega
  rw [hl, List.drop_left' rfl]
  simp [Function.comp_def]

end Segs

/-! ## The selected words of segment lists -/

section Den

variable {P : DecoProgram} (D : DecoReading R)

/-- The selected word of a concatenation of selections is the concatenation of their selected words. -/
theorem DecoSel.den_catAll : ∀ xs : List (DecoSel R R.Perms),
    DecoSel.den P D (DecoSel.catAll xs) = (xs.map (DecoSel.den P D)).flatten
  | [] => rfl
  | x :: xs => by
      simp only [DecoSel.catAll, DecoSel.den_cat, List.map_cons, List.flatten_cons, DecoSel.den_catAll xs]

/-- The length of the segment word is the sum of the lengths of the segment nodes. -/
theorem length_segWord {G : Type} (ks : List (ℕ × Bool × G)) :
    (segWord P ks).length = (ks.map fun k => P.len k.1).sum := by
  simp only [segWord, List.length_flatten, List.map_map, Function.comp_def, length_pw_erase]

/-- The length of the selected word of the segments of a list, each in the orientation `f`. -/
theorem length_den_refs (f : ℕ × Bool × R.Perms → Bool) (ks : List (ℕ × Bool × R.Perms)) :
    ((ks.map fun k => DecoSel.den P D (.ref k.1 k.2.2 (f k))).flatten).length = (segWord P ks).length := by
  rw [length_segWord]
  simp only [List.length_flatten, List.map_map, Function.comp_def, length_den_ref]

/-- The selected word of the reversed references has the length of the segment word. -/
theorem length_den_refs_reverse (f : ℕ × Bool × R.Perms → Bool) (ks : List (ℕ × Bool × R.Perms)) :
    ((ks.reverse.map fun k => DecoSel.den P D (.ref k.1 k.2.2 (f k))).flatten).length = (segWord P ks).length := by
  rw [length_segWord]
  simp only [List.length_flatten, List.map_reverse, List.map_map, Function.comp_def, length_den_ref, List.sum_reverse]

/-- The selected word of the cup segments of a list headed by `k`. -/
theorem den_cupSegs_cons (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) :
    DecoSel.den P D (cupSegs (k :: ks)) =
      (DecoSel.den P D (.ref k.1 k.2.2 (!k.2.1)) ++
          (ks.map fun k => DecoSel.den P D (.ref k.1 k.2.2 (!k.2.1))).flatten) ++
        ((ks.reverse.map fun k => DecoSel.den P D (.ref k.1 k.2.2 k.2.1)).flatten ++
          DecoSel.den P D (.ref k.1 k.2.2 k.2.1)) ∧
    DecoSel.den P D (cupSegs ks) = (ks.map fun k => DecoSel.den P D (.ref k.1 k.2.2 (!k.2.1))).flatten ++
      (ks.reverse.map fun k => DecoSel.den P D (.ref k.1 k.2.2 k.2.1)).flatten := by
  constructor
  · simp only [cupSegs, DecoSel.den_catAll, List.map_append, List.map_map, Function.comp_def, List.flatten_append,
      List.map_cons, List.reverse_cons, List.flatten_cons, List.map_nil, List.flatten_nil, List.append_nil,
      List.append_assoc]
  · simp only [cupSegs, DecoSel.den_catAll, List.map_append, List.map_map, Function.comp_def, List.flatten_append]

/-- The selected word of the cap segments of a list headed by `k`. -/
theorem den_capSegs_cons (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) :
    DecoSel.den P D (capSegs (k :: ks)) =
      ((ks.reverse.map fun k => DecoSel.den P D (.ref k.1 k.2.2 k.2.1)).flatten ++
          DecoSel.den P D (.ref k.1 k.2.2 k.2.1)) ++
        (DecoSel.den P D (.ref k.1 k.2.2 (!k.2.1)) ++
          (ks.map fun k => DecoSel.den P D (.ref k.1 k.2.2 (!k.2.1))).flatten) ∧
    DecoSel.den P D (capSegs ks) = (ks.reverse.map fun k => DecoSel.den P D (.ref k.1 k.2.2 k.2.1)).flatten ++
      (ks.map fun k => DecoSel.den P D (.ref k.1 k.2.2 (!k.2.1))).flatten := by
  constructor
  · simp only [capSegs, DecoSel.den_catAll, List.map_append, List.map_map, Function.comp_def, List.flatten_append,
      List.map_cons, List.reverse_cons, List.flatten_cons, List.map_nil, List.flatten_nil, List.append_nil,
      List.append_assoc]
  · simp only [capSegs, DecoSel.den_catAll, List.map_append, List.map_map, Function.comp_def, List.flatten_append]

/-- **The slots of the read cups of the first segment and of the rest**: the split step passes the slots of the key of
the first segment and those of the rest. -/
theorem den_cupSegs_split (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) :
    DecoSel.den P D (DecoSel.cat (DecoSel.take P D (P.len k.1) (cupSegs (k :: ks)))
        (DecoSel.drop P D (P.len k.1 + ((segWord P ks).length + (segWord P ks).length)) (cupSegs (k :: ks)))) =
        DecoSel.den P D (cupSel (k.1, k.2.1) k.2.2) ∧
      DecoSel.den P D (DecoSel.take P D ((segWord P ks).length + (segWord P ks).length)
        (DecoSel.drop P D (P.len k.1) (cupSegs (k :: ks)))) = DecoSel.den P D (cupSegs ks) := by
  obtain ⟨h1, h2⟩ := den_cupSegs_cons (P := P) D k ks
  simp only [DecoSel.den_cat, DecoSel.den_take, DecoSel.den_drop, h1, h2, den_cupSel]
  exact split4 _ _ _ _ (length_den_ref D _ _ _) (length_den_refs D _ ks) (length_den_refs_reverse D _ ks)

/-- **The slots of the read caps of the first segment and of the rest.** -/
theorem den_capSegs_split (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) :
    DecoSel.den P D (DecoSel.take P D (P.len k.1 + P.len k.1)
        (DecoSel.drop P D (segWord P ks).length (capSegs (k :: ks)))) = DecoSel.den P D (capSel (k.1, k.2.1) k.2.2) ∧
      DecoSel.den P D (DecoSel.cat (DecoSel.take P D (segWord P ks).length (capSegs (k :: ks)))
        (DecoSel.drop P D ((segWord P ks).length + (P.len k.1 + P.len k.1)) (capSegs (k :: ks)))) =
        DecoSel.den P D (capSegs ks) := by
  obtain ⟨h1, h2⟩ := den_capSegs_cons (P := P) D k ks
  simp only [DecoSel.den_cat, DecoSel.den_take, DecoSel.den_drop, h1, h2, den_capSel]
  have hA := length_den_refs_reverse (P := P) D (fun k => k.2.1) ks
  have hB := length_den_ref (P := P) D k.1 k.2.2 k.2.1
  have hC := length_den_ref (P := P) D k.1 k.2.2 (!k.2.1)
  exact ⟨(split4 _ _ _ _ hA hB hC).2, (split4 _ _ _ _ hA hB hC).1⟩

/-- Moving the cap segments by `h` moves their selected word by `h`. -/
theorem den_move_capSegs (h : R.Perms) (ks : List (ℕ × Bool × R.Perms)) :
    DecoSel.den P D (DecoSel.move h (capSegs ks)) = SelWord.move h (DecoSel.den P D (capSegs ks)) :=
  DecoSel.den_move P D h _

end Den

/-! ## The read cup of a segment list -/

section ReadCups

variable (lo : Letter → Fin R.letters) (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])
  (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

/-- **The read cup of a list of segments by the keys of its segments** (Lemma 14.37): the keyed read cup of the only
segment, and otherwise the split step of the keyed read cup of the first segment around the read cup of the rest; the
read cup of the empty word letter by letter. -/
def readCupsM : List (ℕ × Bool × R.Perms) → R.Perms → Fin M.blocks → T.Entry
  | [], h, col => readCupL lo letterCup (decoAlg P D) T couponOut carries leaf letterH [] h (cupSegs []) col
  | [k], h, col => readCupM lo letterCup P D T couponOut carries leaf letterH idF k.1 k.2.1 k.2.2 h col
  | k :: k' :: ks, h, col =>
      readCupStep (decoAlg P D) T (P.len k.1) (segWord P (k' :: ks)).length
        (fun h' _ c' => readCupM lo letterCup P D T couponOut carries leaf letterH idF k.1 k.2.1 k.2.2 h' c')
        (fun h' _ c' => readCupsM (k' :: ks) h' c') idF idF h (cupSegs (k :: k' :: ks)) col

open Classical in
/-- The read cup of a list of segments reading the keys at their slots, and letter by letter elsewhere. -/
def readCupsC (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (τ : (decoAlg P D).Sel) (col : Fin M.blocks) : T.Entry :=
  if (decoAlg P D).den τ = (decoAlg P D).den (cupSegs ks) then
    readCupsM lo letterCup P D T couponOut carries leaf letterH idF ks h col
  else readCupL lo letterCup (decoAlg P D) T couponOut carries leaf letterH (segWord P ks) h τ col

end ReadCups

section ReadCupsSpec

variable {lo : Letter → Fin R.letters} {letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]}
  {P : DecoProgram} {D : DecoReading R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}
  {idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}

/-- **The read cup of a list of segments represents the read cup of its word at the slots of its keys**, through the
handle reading the keys at their slots and letter by letter elsewhere (Lemmas 14.23 and 14.37), when the leaves
represent their full rows at their output words on line letters. -/
theorem readCupsC_rep_out (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hFcup : ∀ a, Forced R laws (letterCup a))
    (cups : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCup a) (cupRep 1))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hletter : ∀ a,
      ReadCupRep (laws := laws) (hsize := hsize) lo letterCup (decoAlg P D) T couponOut (letterH a) W [a])
    (hid : ∀ w, IdRep (decoAlg P D) T idF W w) :
    ∀ ks : List (ℕ × Bool × R.Perms),
      ReadCupRep (laws := laws) (hsize := hsize) lo letterCup (decoAlg P D) T couponOut
        (fun h τ col => readCupsC lo letterCup P D T couponOut carries leaf letterH idF ks h τ col) W
        (segWord P ks) := by
  have keyRep := readCupC_rep_out W couponLetters couponSel hFcup cups hbank hleaf hletter hid
  intro ks
  induction ks with
  | nil =>
      have fb := readCupL_spec_out W couponLetters couponSel hFcup cups hbank hleaf hletter
        (segWord P ([] : List (ℕ × Bool × R.Perms)))
      intro hl ℓ h h' hc hh τ hτ su eu sv ev col hsv
      beta_reduce
      unfold readCupsC
      split_ifs with hd
      · exact fb hl ℓ h h' hc hh _ (hd.symm.trans hτ) su eu sv ev col hsv
      · exact fb hl ℓ h h' hc hh τ hτ su eu sv ev col hsv
  | cons k ks IH =>
      have fb := readCupL_spec_out W couponLetters couponSel hFcup cups hbank hleaf hletter (segWord P (k :: ks))
      intro hl ℓ h h' hc hh τ hτ su eu sv ev col hsv
      beta_reduce
      unfold readCupsC
      split_ifs with hd
      swap
      · exact fb hl ℓ h h' hc hh τ hτ su eu sv ev col hsv
      have hτk : (decoAlg P D).den (cupSegs (k :: ks)) =
          outSel couponOut (readCup lo letterCup (segWord P (k :: ks))) ℓ [] := hd.symm.trans hτ
      cases ks with
      | nil =>
          have hw : segWord P [k] = pw (eraseDecorated P) k.1 k.2.1 := by simp [segWord]
          have rep := ReadCupRep.congr lo letterCup (decoAlg P D) T couponOut hw (keyRep k.1 k.2.1 k.2.2)
          have hk := rep hl ℓ h h' hc hh (cupSegs [k]) hτk su eu sv ev col hsv
          unfold readCupC at hk
          beta_reduce at hk
          have hdk : (decoAlg P D).den (cupSegs [k]) = (decoAlg P D).den (cupSel (k.1, k.2.1) k.2.2) := by
            change DecoSel.den P D (cupSegs [k]) = DecoSel.den P D (cupSel (k.1, k.2.1) k.2.2)
            rw [(den_cupSegs_cons (P := P) D k []).1, den_cupSel]
            simp
          simp only [hdk, ↓reduceIte] at hk
          exact hk
      | cons k' ks =>
          have hw : segWord P (k :: k' :: ks) = pw (eraseDecorated P) k.1 k.2.1 ++ segWord P (k' :: ks) := rfl
          have rep := ReadCupRep.congr lo letterCup (decoAlg P D) T couponOut hw
            (readCupStep_rep W couponLetters hFcup cups hbank _ _ (keyRep k.1 k.2.1 k.2.2) IH (hid _) (hid _))
          have hk := rep hl ℓ h h' hc hh (cupSegs (k :: k' :: ks)) hτk su eu sv ev col hsv
          rw [length_pw_erase] at hk
          have hs := den_cupSegs_split (P := P) D k (k' :: ks)
          rw [readCupStep_congr (A := decoAlg P D) (T := T) _ _ idF idF h
            (show (decoAlg P D).Sel from cupSegs (k :: k' :: ks)) col (fun c' => ?_) (fun c' => ?_)] at hk
          · exact hk
          · unfold readCupC; split_ifs with hcd
            · rfl
            · exact (hcd hs.1).elim
          · unfold readCupsC; split_ifs with hcd
            · rfl
            · exact (hcd hs.2).elim

end ReadCupsSpec

/-! ## The read cap of a segment list -/

section ReadCaps

variable (lo : Letter → Fin R.letters) (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

/-- **The read cap of a list of segments by the keys of its segments** at the twist `h` (Lemma 14.37): its slots are
`capSegs ks` and its input the slots moved back by the twist; the keyed read cap of the only segment, and otherwise the
split step of the keyed read cap of the first segment inside the read cap of the rest; the read cap of the empty word
through its expansion. -/
def readCapsM : List (ℕ × Bool × R.Perms) → R.Perms → Fin M.blocks → T.Entry
  | [], h, col => capFallback lo letterCap hF (decoAlg P D) T couponOut carries leaf [] h
      (DecoSel.move h⁻¹ (capSegs [])) (capSegs []) col
  | [k], h, col => readCapM lo letterCap hF P D T couponOut carries leaf idF k.1 k.2.1 k.2.2 h col
  | k :: k' :: ks, h, col =>
      readCapStep (decoAlg P D) T (P.len k.1) (segWord P (k' :: ks)).length
        (fun h' _ _ c' => readCapM lo letterCap hF P D T couponOut carries leaf idF k.1 k.2.1 k.2.2 h' c')
        (fun h' _ _ c' => readCapsM (k' :: ks) h' c') idF idF h (DecoSel.move h⁻¹ (capSegs (k :: k' :: ks)))
        (capSegs (k :: k' :: ks)) col

open Classical in
/-- The read cap of a list of segments reading the keys at their slots and inputs, and through its expansion
elsewhere. -/
def readCapsC (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (σ τ : (decoAlg P D).Sel) (col : Fin M.blocks) : T.Entry :=
  if (decoAlg P D).den τ = (decoAlg P D).den (capSegs ks) ∧
      (decoAlg P D).den σ = (decoAlg P D).den (DecoSel.move h⁻¹ (capSegs ks)) then
    readCapsM lo letterCap hF P D T couponOut carries leaf idF ks h col
  else capFallback lo letterCap hF (decoAlg P D) T couponOut carries leaf (segWord P ks) h σ τ col

end ReadCaps

section ReadCapsSpec

variable {lo : Letter → Fin R.letters} {letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {P : DecoProgram} {D : DecoReading R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}

/-- **The read cap of a list of segments represents the read cap of its word at the slots and inputs of its keys**
(Lemmas 14.23 and 14.37), when the leaves represent their full rows at their output words on line letters. -/
theorem readCapsC_rep_out (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hsel : ∀ a, Expr.SelNodes carries (letterCap a))
    (caps : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCap a) (capRep 1))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hid : ∀ w, IdRep (decoAlg P D) T idF W w) :
    ∀ ks : List (ℕ × Bool × R.Perms),
      ReadCapRep (laws := laws) (hsize := hsize) lo letterCap (decoAlg P D) T couponOut
        (fun h σ τ col => readCapsC lo letterCap hF P D T couponOut carries leaf idF ks h σ τ col) W
        (segWord P ks) := by
  have keyRep := readCapC_rep_out (hF := hF) W couponLetters couponSel hsel caps hbank hleaf hid
  intro ks
  induction ks with
  | nil =>
      have fb := capFallback_rep_out (A := decoAlg P D) (T := T) hF W couponLetters couponSel hsel hbank hleaf
        (segWord P ([] : List (ℕ × Bool × R.Perms)))
      intro hl ℓ h h' hc hh σ su hσ eu τ hτ sv ev col hsv
      beta_reduce
      unfold readCapsC
      split_ifs with hd
      · obtain ⟨hdτ, hdσ⟩ := hd
        exact fb hl ℓ h h' hc hh _ su (hdσ.symm.trans hσ) eu _ (hdτ.symm.trans hτ) sv ev col hsv
      · exact fb hl ℓ h h' hc hh σ su hσ eu τ hτ sv ev col hsv
  | cons k ks IH =>
      have fb := capFallback_rep_out (A := decoAlg P D) (T := T) hF W couponLetters couponSel hsel hbank hleaf
        (segWord P (k :: ks))
      intro hl ℓ h h' hc hh σ su hσ eu τ hτ sv ev col hsv
      beta_reduce
      unfold readCapsC
      split_ifs with hd
      swap
      · exact fb hl ℓ h h' hc hh σ su hσ eu τ hτ sv ev col hsv
      obtain ⟨hdτ, hdσ⟩ := hd
      have hσk : (decoAlg P D).den (DecoSel.move h⁻¹ (capSegs (k :: ks))) = su := hdσ.symm.trans hσ
      have hτk : (decoAlg P D).den (capSegs (k :: ks)) =
          outSel couponOut (SymPlGH.Record.Direct.readsOn (S := R.signature)
            ((WordNode.dualWord (segWord P (k :: ks)) ++ segWord P (k :: ks)).map lo)) ℓ.2.1 su := hdτ.symm.trans hτ
      cases ks with
      | nil =>
          have hw : segWord P [k] = pw (eraseDecorated P) k.1 k.2.1 := by simp [segWord]
          have rep := ReadCapRep.congr lo letterCap (decoAlg P D) T couponOut hw (keyRep k.1 k.2.1 k.2.2)
          have hk := rep hl ℓ h h' hc hh _ su hσk eu (capSegs [k]) hτk sv ev col hsv
          unfold readCapC at hk
          beta_reduce at hk
          have hdk : (decoAlg P D).den (capSegs [k]) = (decoAlg P D).den (capSel (k.1, k.2.1) k.2.2) := by
            change DecoSel.den P D (capSegs [k]) = DecoSel.den P D (capSel (k.1, k.2.1) k.2.2)
            rw [(den_capSegs_cons (P := P) D k []).1, den_capSel]
            simp
          have hdk' : (decoAlg P D).den (DecoSel.move h⁻¹ (capSegs [k])) =
              (decoAlg P D).den (capSel (k.1, k.2.1) (h⁻¹ * k.2.2)) := by
            change DecoSel.den P D (DecoSel.move h⁻¹ (capSegs [k])) =
              DecoSel.den P D (capSel (k.1, k.2.1) (h⁻¹ * k.2.2))
            rw [den_move_capSegs, ← den_move_capSel]
            rw [DecoSel.den_move]
            exact congrArg (SelWord.move h⁻¹) hdk
          simp only [hdk, hdk', and_self, ↓reduceIte] at hk
          exact hk
      | cons k' ks =>
          have hw : segWord P (k :: k' :: ks) = pw (eraseDecorated P) k.1 k.2.1 ++ segWord P (k' :: ks) := rfl
          have rep := ReadCapRep.congr lo letterCap (decoAlg P D) T couponOut hw
            (readCapStep_rep W couponLetters hF caps hbank _ _ (keyRep k.1 k.2.1 k.2.2) IH (hid _) (hid _))
          have hk := rep hl ℓ h h' hc hh _ su hσk eu (capSegs (k :: k' :: ks)) hτk sv ev col hsv
          rw [length_pw_erase] at hk
          have hs := den_capSegs_split (P := P) D k (k' :: ks)
          rw [readCapStep_congr (A := decoAlg P D) (T := T) _ _ idF idF h
            (show (decoAlg P D).Sel from DecoSel.move h⁻¹ (capSegs (k :: k' :: ks)))
            (show (decoAlg P D).Sel from capSegs (k :: k' :: ks)) col (fun c' => ?_) (fun c' => ?_)] at hk
          · exact hk
          · unfold readCapC; split_ifs with hcd
            · rfl
            · refine (hcd ⟨hs.1, ?_⟩).elim
              change DecoSel.den P D (DecoSel.drop P D _ (DecoSel.take P D _
                (DecoSel.move h⁻¹ (capSegs (k :: k' :: ks))))) = DecoSel.den P D (capSel (k.1, k.2.1) (h⁻¹ * k.2.2))
              rw [DecoSel.den_drop, DecoSel.den_take, take_drop_take, DecoSel.den_move, ← SelWord.move_drop,
                ← SelWord.move_take, ← DecoSel.den_drop P D, ← DecoSel.den_take P D, hs.1, ← DecoSel.den_move,
                den_move_capSel]
          · unfold readCapsC; split_ifs with hcd
            · rfl
            · refine (hcd ⟨hs.2, ?_⟩).elim
              have e : DecoSel.den P D (DecoSel.move h (DecoSel.move h⁻¹ (capSegs (k :: k' :: ks)))) =
                  DecoSel.den P D (capSegs (k :: k' :: ks)) := by
                rw [DecoSel.den_move, DecoSel.den_move, ← SelWord.move_mul, mul_inv_cancel, SelWord.move_one]
              change DecoSel.den P D (DecoSel.cat
                (DecoSel.take P D _ (DecoSel.move h (DecoSel.move h⁻¹ (capSegs (k :: k' :: ks)))))
                (DecoSel.drop P D _ (DecoSel.move h (DecoSel.move h⁻¹ (capSegs (k :: k' :: ks)))))) =
                DecoSel.den P D (DecoSel.move 1⁻¹ (capSegs (k' :: ks)))
              have hs2 := hs.2
              simp only [DecoSel.den_cat, DecoSel.den_take, DecoSel.den_drop] at hs2 ⊢
              rw [e, hs2, inv_one, DecoSel.den_move, SelWord.move_one]

end ReadCapsSpec

end SymPlGH.Evaluation.Odd.Record
