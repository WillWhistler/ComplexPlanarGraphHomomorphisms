module

public import SymPlGH.Even.Direct.Elim.ElimTypedCap

/-!
# The steps of the elimination keep the states in order for the typing

Lemmas 13.25 and 14.37, on the elimination of Lemmas 14.23, 14.34 and 14.37.

A marked state is in order for the typing (`StOK`) when it is typed, its top label is its twist, its output is the word
of its row, its keys are distinct word nodes, every port has one member per segment, and the read cup and read cap at
every port read the letters of their words at the lifts before the letters. Rotations, tensor products and
caps keep it (`stOK_rot`, `stOK_rotKM`, `stOK_tensor`, `stOK_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Tables

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ)
  (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- **The references of a value have at most one letter.** -/
def OneLetterRefs {G : Type} : DecoSel R₀ G → Prop
  | .lit _ => True
  | .ref j _ b => (decoWordAt P j b).length ≤ 1
  | .cat x y => OneLetterRefs x ∧ OneLetterRefs y
  | .dupRef _ _ _ _ => True

/-- The references of a value read through a map are those of the value. -/
theorem oneLetterRefs_map {G G' : Type} (f : G → G') :
    ∀ σ : DecoSel R₀ G, OneLetterRefs P (σ.map f) ↔ OneLetterRefs P σ
  | .lit _ => Iff.rfl
  | .ref _ _ _ => Iff.rfl
  | .cat x y => by simp only [DecoSel.map, OneLetterRefs, oneLetterRefs_map f x, oneLetterRefs_map f y]
  | .dupRef _ _ _ _ => Iff.rfl

/-- A table word node. -/
def IsTableC {n : ℕ} {S : CouponSignature n} : CExpr S → Prop
  | .table _ _ _ => True
  | _ => False

/-- **The values at the table nodes of a state have references of at most one letter.** -/
def TabOK (x : NodeW R₀) : Prop :=
  ∀ t ∈ x.2.2.1, IsTableC ((wordNodesC x.1).getD t.1 (.identity (0, false))) → OneLetterRefs P t.2

variable {P}

/-- **A rotation keeps the values at the table nodes**, its new values being at a cup and a cap. -/
theorem tabOK_rotNodeW {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀} (hkeys : KeysOK x) (h : TabOK P x) :
    TabOK P (rotNodeW segs e0 addr p row x) := by
  intro t ht htab
  rw [turns_rotNodeW] at ht
  simp only [List.mem_append, List.mem_singleton] at ht
  rcases ht with (rfl | ht) | rfl
  · rw [rotNodeW_fst, wordNodesC_rotNode] at htab
    exact htab.elim
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    have hk := hkeys.2 t₀ ht₀
    rw [rotNodeW_fst, wordNodesC_rotNode_inner e0 addr p row x.1 _ (by rwa [nWord_eq_wordCount])] at htab
    rw [oneLetterRefs_map]
    exact h t₀ ht₀ htab
  · have e : wordCount (CExpr.comp (.cup ((portAt addr p).1, !(portAt addr p).2))
        (.tensor (.tensor (.identity ((portAt addr p).1, !(portAt addr p).2)) x.1) (.identity (portAt addr p)))) =
        nWord x.1 + 3 := by
      simp only [wordCount, ← nWord_eq_wordCount]
      omega
    rw [rotNodeW_fst, e, wordNodesC_rotNode_cap] at htab
    exact htab.elim

/-- **A cap keeps the values at the table nodes**, its new value being at a cap. -/
theorem tabOK_capNodeW {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀} (hkeys : KeysOK x) (h : TabOK P x) :
    TabOK P (capNodeW segs e0 addr ent p' row x) := by
  intro t ht htab
  have e : (capNodeW segs e0 addr ent p' row x).1 = capNode e0 addr p' row x.1 := rfl
  rw [turns_capNodeW, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    have hk := hkeys.2 t₀ ht₀
    rw [e, wordNodesC_capNode,
      List.getD_append _ _ _ _ (by rw [length_wordNodesC, nWord_eq_wordCount]; exact hk)] at htab
    rw [oneLetterRefs_map]
    exact h t₀ ht₀ htab
  · rw [e, wordNodesC_capNode,
      List.getD_append_right _ _ _ _ (le_of_eq (by rw [length_wordNodesC, ← nWord_eq_wordCount])), length_wordNodesC,
      ← nWord_eq_wordCount, Nat.sub_self] at htab
    exact htab.elim

/-- **The tensor product keeps the values at the table nodes.** -/
theorem tabOK_tensorW {x y : NodeW R₀} (hkx : KeysOK x) (hx : TabOK P x) (hy : TabOK P y) :
    TabOK P (tensorW x y) := by
  intro t ht htab
  have e : (tensorW x y).1 = .tensor x.1 y.1 := rfl
  rw [e, wordNodesC] at htab
  simp only [tensorW, List.mem_append] at ht
  rcases ht with ht | ht
  · have hk := hkx.2 t ht
    rw [List.getD_append _ _ _ _ (by rw [length_wordNodesC, nWord_eq_wordCount]; exact hk)] at htab
    exact hx t ht htab
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    rw [Nat.add_comm, ← nWord_eq_wordCount, ← length_wordNodesC x.1, getD_append_length_add] at htab
    rw [oneLetterRefs_map]
    exact hy t₀ ht₀ htab

end Tables

section Steps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- Lengths matching the port segments are lengths matching the segments of the ribbons. -/
theorem lens_iff (row : List (ℕ × Bool)) (mss : List (List AccTerm)) :
    List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) row mss ↔
      List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss := by
  simp only [length_portSegsW]

/-- **A marked state in order for the typing**: typed, its top label its twist, its output the word of its row, its
keys distinct word nodes, one member per segment of every port, the read cup and read cap at every port reading the
letters of their words at the lifts before the letters, the values at its table nodes with references of at most one
letter. -/
def StOK (s : List (ℕ × Bool) × (NodeW R₀ × StartMarks)) : Prop :=
  TypedSt T X ws wp st tw P segs addr ent rr s.1 s.2.1 s.2.2 ∧ TwistOK T X ws addr s.1 s.2.1 ∧
    OutOK X ws addr s.1 s.2.1 ∧ KeysOK s.2.1 ∧ Lens segs (mapSnd Prod.fst s) ∧
    (∀ q ∈ s.1, SlotsAt T X ws wp (portAt addr q)) ∧ TabOK P s.2.1

/-- Appending related entries keeps a pointwise relation. -/
theorem forall₂_append_single {α β : Type} {Rr : α → β → Prop} :
    ∀ {l : List α} {l' : List β} {a : α} {b : β}, List.Forall₂ Rr l l' → Rr a b →
      List.Forall₂ Rr (l ++ [a]) (l' ++ [b])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons h t, hab => .cons h (forall₂_append_single t hab)

variable {T X ws wp st tw P segs e0 addr ent rr}

/-- The output of a rotated state is the word of its rotated row. -/
theorem outOK_rot (empty : ws.word e0 = []) {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀} :
    OutOK X ws addr (row ++ [p]) (rotNodeW segs e0 addr p row x) :=
  outLettersC_rotNode X ws e0 addr empty p row x.1

/-- The output of a cap is the word of the rest of the row. -/
theorem outOK_cap (empty : ws.word e0 = []) {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀} :
    OutOK X ws addr row (capNodeW segs e0 addr ent p' row x) :=
  outLettersC_capNode X ws addr e0 empty p' row x.1

/-- The tensor of nodes with admissible outputs has admissible outputs. -/
theorem outOK_tensor {rowx rowy : List (ℕ × Bool)} {x y : NodeW R₀} (hx : OutOK X ws addr rowx x)
    (hy : OutOK X ws addr rowy y) : OutOK X ws addr (rowx ++ rowy) (tensorW x y) := by
  show outLettersC X ws x.1 ++ outLettersC X ws y.1 = _
  rw [hx, hy, rowWordLetters_append]

variable (T X ws st tw P segs e0 addr ent rr) in
/-- **The top label of a cap is its twist**: the two capped ports have inverse permutations. -/
theorem twistOK_capNodeW (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀}
    (htw : TwistOK T X ws addr ((p'.1, !p'.2) :: p' :: row) x) :
    TwistOK T X ws addr row (capNodeW segs e0 addr ent p' row x) := by
  intro ρ leaf fr hleaf
  have hleaf0 : LeafAt T X ws x.1 ρ leaf := by
    intro j hj
    have := hleaf j (by rwa [capNodeW_fst', varKinds_capNode])
    rwa [capNodeW_fst', occLifts_capNode] at this
  rw [capNodeW_fst']
  simp only [capNode, rootTerm, AccTerm.eval, eval_rootTerm_idRow, mul_one, one_mul]
  rw [htw ρ leaf fr hleaf0, rowWordLetters_cons X ws addr (p'.1, !p'.2), rowWordLetters_cons X ws addr p',
    leftLift_append, leftLift_append, ← hseg (p'.1, !p'.2), ← hseg p']
  simp only [leftLift]
  rw [wordPerm_segsLetters_dual T X.letterOf P hmate segs p']
  group

variable (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
  (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
  (empty : ws.word e0 = [])

include hmate hseg empty in
/-- **A rotation keeps a marked state in order for the typing.** -/
theorem stOK_rot {p : ℕ × Bool} {row : List (ℕ × Bool)} {c : NodeW R₀ × StartMarks}
    (h : StOK T X ws wp st tw P segs addr ent rr (p :: row, c)) :
    StOK T X ws wp st tw P segs addr ent rr (row ++ [p], (rotNodeW segs e0 addr p row c.1, rotMarks c.2)) := by
  obtain ⟨hT, htw, hout, hkeys, hlens, hsl, htab⟩ := h
  have hlens' : List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) (p :: row) c.1.2.1 :=
    (lens_iff segs _ _).mpr hlens
  refine ⟨typedSt_rotNodeW T X ws wp st tw P segs e0 addr ent rr hmate hseg empty htw hkeys
    (hsl p List.mem_cons_self) hlens' hT, twistOK_rotNodeW T X ws segs e0 addr htw, outOK_rot empty,
    keysOK_rotNodeW segs e0 addr p row c.1 hkeys, ?_, fun q hq => hsl q ?_, tabOK_rotNodeW segs e0 addr hkeys htab⟩
  swap
  · rcases List.mem_append.mp hq with h | h
    · exact List.mem_cons_of_mem _ h
    · rw [List.mem_singleton.mp h]
      exact List.mem_cons_self
  obtain ⟨ms, mss, hx, hms, hmssF⟩ : ∃ ms mss, c.1.2.1 = ms :: mss ∧ ms.length = (segs p.1).length ∧
      List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss := by
    unfold Lens at hlens
    cases h' : c.1.2.1 with
    | nil => rw [h'] at hlens; cases hlens
    | cons ms mss =>
        rw [h'] at hlens
        cases hlens with
        | cons a b => exact ⟨ms, mss, rfl, a, b⟩
  show List.Forall₂ _ (row ++ [p]) (rotNodeW segs e0 addr p row c.1).2.1
  rw [members_rotNodeW, hx, List.tail_cons, List.headD_cons]
  exact forall₂_append_single hmssF (by simpa using hms)

include hmate hseg empty in
/-- **Rotations keep a marked state in order for the typing.** -/
theorem stOK_rotKM : ∀ (k : ℕ) (s : List (ℕ × Bool) × (NodeW R₀ × StartMarks)),
    StOK T X ws wp st tw P segs addr ent rr s → StOK T X ws wp st tw P segs addr ent rr (rotKM segs e0 addr k s)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      rw [rotKM]
      exact stOK_rotKM k _ (stOK_rot hmate hseg empty h)

/-- **The tensor product keeps marked states in order for the typing.** -/
theorem stOK_tensor {x y : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (hx : StOK T X ws wp st tw P segs addr ent rr x) (hy : StOK T X ws wp st tw P segs addr ent rr y) :
    StOK T X ws wp st tw P segs addr ent rr
      (x.1 ++ y.1, (tensorW x.2.1 y.2.1, tensorMarks x.2.1.1 x.2.2 y.2.2)) := by
  obtain ⟨hTx, htwx, houtx, hkx, hlx, hsx, htx⟩ := hx
  obtain ⟨hTy, htwy, houty, hky, hly, hsy, hty⟩ := hy
  have hlen : x.2.1.2.1.length = x.1.length := hlx.length_eq.symm
  refine ⟨typedSt_tensorW hlen houty hkx hTx hTy, twistOK_tensorW houty htwx htwy, outOK_tensor houtx houty,
    keysOK_tensorW x.2.1 y.2.1 hkx hky, lens_tensor segs (x := mapSnd Prod.fst x) (y := mapSnd Prod.fst y) hlx hly,
    fun q hq => ?_, tabOK_tensorW hkx htx hty⟩
  rcases List.mem_append.mp hq with h | h
  · exact hsx q h
  · exact hsy q h

variable (rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ)

include hmate hseg empty in
/-- **A cap keeps a ranked marked state in order for the typing.** -/
theorem stOK_cap {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀} {mk : StartMarks}
    (h : StOK T X ws wp st tw P segs addr ent rr ((p'.1, !p'.2) :: p' :: row, (x, mk)))
    (hRk : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: row) x)
    (hle : (ent (p'.1, !p'.2)).length = (x.2.1.headD []).length)
    (mE : ∀ i < (x.2.1.headD []).length,
      (ent p').getD ((x.2.1.headD []).length - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (mR : ∀ i < (x.2.1.headD []).length, rr p' ((x.2.1.headD []).length - 1 - i) = rr (p'.1, !p'.2) i) :
    StOK T X ws wp st tw P segs addr ent rr (row, (capNodeW segs e0 addr ent p' row x, mk)) := by
  obtain ⟨hT, htw, hout, hkeys, hlens, hsl, htab⟩ := h
  have hlens' : List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) ((p'.1, !p'.2) :: p' :: row)
      x.2.1 := (lens_iff segs _ _).mpr hlens
  exact ⟨typedSt_capNodeW T X ws wp st tw P segs e0 addr ent rr rd rankOf hmate hseg empty hkeys
    (hsl p' (List.mem_cons_of_mem _ List.mem_cons_self)) hlens' hRk hle mE mR hT,
    twistOK_capNodeW T X ws P segs e0 addr ent hmate hseg htw, outOK_cap empty,
    keysOK_capNodeW segs e0 addr ent p' row x hkeys, lens_capNodeW ent segs e0 addr p' row x hlens,
    fun q hq => hsl q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)), tabOK_capNodeW segs e0 addr ent hkeys htab⟩

end Steps

end SymPlGH.Record.Direct
