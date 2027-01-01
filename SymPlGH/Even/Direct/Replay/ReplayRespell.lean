module

public import SymPlGH.Even.Direct.Replay.ReplayDecoCopy
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsMoves
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsTrace
public import SymPlGH.Even.Direct.StripLabels
public import SymPlGH.Even.Direct.OwnerCopiesShape

/-!
# The terminal state respelled: one word per occurrence

Lemma 14.34 (every owner recipe is typed by its own segments) and Lemma 14.23 (the word program is persistent).

An owner recipe may read one address at two occurrences that carry different strands. The respelled state follows the
word program by shifted copies of itself, one per word occurrence of the owner recipes, the `k`-th copy with every
child moved by `(k + 1) * N` (`respellWords`), and lets the `k`-th occurrence read its copy (`Expr.respellFrom`,
`respellState`); the ribbons, the rows, the coupons and the record stay. A node and its copy have one shape
(`CopyRel`), so the respelled recipe has the shape, the words and the value of the recipe (`Expr.RespellRel`), and
distinct occurrences read distinct addresses.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The shifted copies of the word program -/

/-- A node of a word program with its children moved by `o`. -/
def shiftNode (o : ℕ) : WordNode ℕ ℕ → WordNode ℕ ℕ
  | .empty => .empty
  | .letter x d => .letter x d
  | .cat l r => .cat (o + l) (o + r)
  | .dual x => .dual (o + x)

/-- **The word program followed by shifted copies of itself**: the `k`-th copy (`k < M`) is the program with every
child moved by `(k + 1)` times its length. -/
def respellWords (ws : WordProgram) : ℕ → WordProgram
  | 0 => ws
  | M + 1 => respellWords ws M ++ ws.map (shiftNode ((M + 1) * ws.length))

/-- The respelled words repeat the word program once per occurrence plus once. -/
theorem length_respellWords (ws : WordProgram) : ∀ M, (respellWords ws M).length = (M + 1) * ws.length
  | 0 => by simp [respellWords]
  | M + 1 => by
      rw [respellWords, List.length_append, length_respellWords ws M, List.length_map]
      ring

/-- The respelled words extend the word program. -/
theorem respellWords_prefix (ws : WordProgram) : ∀ M, ∃ extra, respellWords ws M = ws ++ extra
  | 0 => ⟨[], by simp [respellWords]⟩
  | M + 1 => by
      obtain ⟨extra, h⟩ := respellWords_prefix ws M
      exact ⟨extra ++ ws.map (shiftNode ((M + 1) * ws.length)), by rw [respellWords, h, List.append_assoc]⟩

/-- **The node of a copy is the shifted node.** -/
theorem getD_respellWords (ws : WordProgram) {a : ℕ} (ha : a < ws.length) :
    ∀ (M k : ℕ), k < M → (respellWords ws M).getD ((k + 1) * ws.length + a) .empty =
      shiftNode ((k + 1) * ws.length) (ws.getD a .empty)
  | 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | M + 1, k, hk => by
      rw [respellWords]
      rcases Nat.lt_or_ge k M with hkM | hkM
      · have hlt : (k + 1) * ws.length + a < (respellWords ws M).length := by
          rw [length_respellWords]
          nlinarith
        rw [List.getD_append _ _ _ _ hlt]
        exact getD_respellWords ws ha M k hkM
      · have hk' : k = M := by omega
        subst hk'
        have hlen := length_respellWords ws k
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getD_eq_getElem _ _ ha]

/-- **A node and its copy have one shape.** -/
theorem copyRel_respellWords (ws : WordProgram) (M k : ℕ) (hk : k < M) :
    ∀ a, a < ws.length → CopyRel ws (respellWords ws M) a ((k + 1) * ws.length + a) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ha
  have hg := getD_respellWords ws ha M k hk
  cases hn : ws.getD a .empty with
  | empty => exact .empty hn (by rw [hg, hn]; rfl)
  | letter x d => exact .letter hn (by rw [hg, hn]; rfl)
  | cat l r =>
      refine .cat hn (by rw [hg, hn]; rfl) (by omega) (by omega) (fun hl => ih l hl (by omega))
        (fun hr => ih r hr (by omega))
  | dual x => exact .dual hn (by rw [hg, hn]; rfl) (by omega) (fun hx => ih x hx (by omega))

/-! ## The respelled recipes -/

namespace Expr

/-- **A recipe respelled from the occurrence `k` on**: its `j`-th word occurrence (counted from `k`, left to right)
reads the address `(j + 1) * N + a` of the copy of its word `a`; with the next occurrence. -/
def respellFrom (N : ℕ) : ℕ → SymPlGH.Record.Direct.Expr → ℕ × SymPlGH.Record.Direct.Expr
  | k, .coupon l s t => (k + 2, .coupon l ((k + 1) * N + s) ((k + 2) * N + t))
  | k, .identity w => (k + 1, .identity ((k + 1) * N + w))
  | k, .cup w => (k + 1, .cup ((k + 1) * N + w))
  | k, .cap w => (k + 1, .cap ((k + 1) * N + w))
  | k, .comp f g =>
      let x := respellFrom N k f
      let y := respellFrom N x.1 g
      (y.1, .comp x.2 y.2)
  | k, .tensor f g =>
      let x := respellFrom N k f
      let y := respellFrom N x.1 g
      (y.1, .tensor x.2 y.2)

/-- **Two recipes of one shape whose word occurrences have one shape** (`CopyRel`): the same coupons, identities,
cups, caps, composites and tensor products, each occurrence of the second of the shape of the matching occurrence of the
first. -/
def RespellRel (ws ws' : WordProgram) : SymPlGH.Record.Direct.Expr → SymPlGH.Record.Direct.Expr → Prop
  | .coupon l s t, .coupon l' s' t' => l = l' ∧ CopyRel ws ws' s s' ∧ CopyRel ws ws' t t'
  | .identity w, .identity w' => CopyRel ws ws' w w'
  | .cup w, .cup w' => CopyRel ws ws' w w'
  | .cap w, .cap w' => CopyRel ws ws' w w'
  | .comp f g, .comp f' g' => RespellRel ws ws' f f' ∧ RespellRel ws ws' g g'
  | .tensor f g, .tensor f' g' => RespellRel ws ws' f f' ∧ RespellRel ws ws' g g'
  | _, _ => False

/-- Respelling a recipe uses one new address per address. -/
theorem respellFrom_fst (N : ℕ) :
    ∀ (r : SymPlGH.Record.Direct.Expr) (k : ℕ), (respellFrom N k r).1 = k + r.addresses.length
  | .coupon _ _ _, k => by simp [respellFrom, Expr.addresses]
  | .identity _, k => by simp [respellFrom, Expr.addresses]
  | .cup _, k => by simp [respellFrom, Expr.addresses]
  | .cap _, k => by simp [respellFrom, Expr.addresses]
  | .comp f g, k => by
      simp only [respellFrom, Expr.addresses, List.length_append]
      rw [respellFrom_fst N g, respellFrom_fst N f]
      omega
  | .tensor f g, k => by
      simp only [respellFrom, Expr.addresses, List.length_append]
      rw [respellFrom_fst N g, respellFrom_fst N f]
      omega

/-- **The `j`-th occurrence of a respelled recipe reads the copy `k + j` of its word.** -/
theorem addresses_respellFrom (N : ℕ) : ∀ (r : SymPlGH.Record.Direct.Expr) (k : ℕ),
    (respellFrom N k r).2.addresses = r.addresses.mapIdx fun i a => (k + i + 1) * N + a
  | .coupon _ _ _, k => by simp [respellFrom, Expr.addresses]
  | .identity _, k => by simp [respellFrom, Expr.addresses]
  | .cup _, k => by simp [respellFrom, Expr.addresses]
  | .cap _, k => by simp [respellFrom, Expr.addresses]
  | .comp f g, k => by
      simp only [respellFrom, Expr.addresses, List.mapIdx_append]
      rw [addresses_respellFrom N f, addresses_respellFrom N g, respellFrom_fst]
      congr 1
      refine List.mapIdx_eq_mapIdx_iff.mpr fun i _ => ?_
      ring_nf
  | .tensor f g, k => by
      simp only [respellFrom, Expr.addresses, List.mapIdx_append]
      rw [addresses_respellFrom N f, addresses_respellFrom N g, respellFrom_fst]
      congr 1
      refine List.mapIdx_eq_mapIdx_iff.mpr fun i _ => ?_
      ring_nf

/-- **A respelled recipe has the shape of the recipe** in the program with its copies, every occurrence inside the
program and every copy it reads written. -/
theorem respellRel_respellFrom (ws : WordProgram) (M : ℕ) : ∀ (r : SymPlGH.Record.Direct.Expr) (k : ℕ),
    r.Within ws.length → k + r.addresses.length ≤ M →
      RespellRel ws (respellWords ws M) r (respellFrom ws.length k r).2
  | .coupon l s t, k, hw, hk => by
      simp only [Expr.addresses, List.length_cons, List.length_nil] at hk
      refine ⟨rfl, copyRel_respellWords ws M k (by omega) s hw.1, ?_⟩
      exact copyRel_respellWords ws M (k + 1) (by omega) t hw.2
  | .identity w, k, hw, hk => by
      simp only [Expr.addresses, List.length_cons, List.length_nil] at hk
      exact copyRel_respellWords ws M k (by omega) w hw
  | .cup w, k, hw, hk => by
      simp only [Expr.addresses, List.length_cons, List.length_nil] at hk
      exact copyRel_respellWords ws M k (by omega) w hw
  | .cap w, k, hw, hk => by
      simp only [Expr.addresses, List.length_cons, List.length_nil] at hk
      exact copyRel_respellWords ws M k (by omega) w hw
  | .comp f g, k, hw, hk => by
      simp only [Expr.addresses, List.length_append] at hk
      refine ⟨respellRel_respellFrom ws M f k hw.1 (by omega), respellRel_respellFrom ws M g _ hw.2 ?_⟩
      rw [respellFrom_fst]
      omega
  | .tensor f g, k, hw, hk => by
      simp only [Expr.addresses, List.length_append] at hk
      refine ⟨respellRel_respellFrom ws M f k hw.1 (by omega), respellRel_respellFrom ws M g _ hw.2 ?_⟩
      rw [respellFrom_fst]
      omega

/-- **Recipes of one shape read one word at their source and their target.** -/
theorem RespellRel.src_tgt {ws ws' : WordProgram} : ∀ {r r' : SymPlGH.Record.Direct.Expr},
    RespellRel ws ws' r r' → r'.src ws' = r.src ws ∧ r'.tgt ws' = r.tgt ws
  | .coupon _ _ _, .coupon _ _ _, h => ⟨h.2.1.word, h.2.2.word⟩
  | .identity _, .identity _, h => ⟨h.word, h.word⟩
  | .cup _, .cup _, h => ⟨rfl, by simp only [Expr.tgt, h.word]⟩
  | .cap _, .cap _, h => ⟨by simp only [Expr.src, h.word], rfl⟩
  | .comp _ _, .comp _ _, h => ⟨(RespellRel.src_tgt h.1).1, (RespellRel.src_tgt h.2).2⟩
  | .tensor _ _, .tensor _ _, h => ⟨by simp only [Expr.src, (RespellRel.src_tgt h.1).1, (RespellRel.src_tgt h.2).1],
      by simp only [Expr.tgt, (RespellRel.src_tgt h.1).2, (RespellRel.src_tgt h.2).2]⟩

/-- **Recipes of one shape have one value.** -/
theorem RespellRel.eval {K : Type} [CommRing K] (A : Alphabet K) {ws ws' : WordProgram} :
    ∀ {r r' : SymPlGH.Record.Direct.Expr}, RespellRel ws ws' r r' → r'.eval A ws' = r.eval A ws
  | .coupon _ _ _, .coupon _ _ _, h => by
      obtain ⟨rfl, hs, ht⟩ := h
      funext o i
      simp only [Expr.eval, hs.word, ht.word]
  | .identity _, .identity _, _ => rfl
  | .cup _, .cup _, h => by
      funext o i
      simp only [Expr.eval, h.word]
  | .cap _, .cap _, h => by
      funext o i
      simp only [Expr.eval, h.word]
  | .comp _ _, .comp _ _, h => by
      funext o i
      simp only [Expr.eval, RespellRel.eval A h.1, RespellRel.eval A h.2, (RespellRel.src_tgt h.1).2,
        (RespellRel.src_tgt h.2).1]
  | .tensor _ _, .tensor _ _, h => by
      funext o i
      simp only [Expr.eval, RespellRel.eval A h.1, RespellRel.eval A h.2, (RespellRel.src_tgt h.1).1,
        (RespellRel.src_tgt h.1).2]

/-- **A respelled recipe reads words of the program with its copies.** -/
theorem respellFrom_within (N M : ℕ) : ∀ (r : SymPlGH.Record.Direct.Expr) (k : ℕ),
    r.Within N → k + r.addresses.length ≤ M → (respellFrom N k r).2.Within ((M + 1) * N)
  | .coupon _ s t, k, hw, hk => by
      simp only [Expr.addresses, List.length_cons, List.length_nil] at hk
      have h1 : (k + 1) * N + s < (M + 1) * N := by nlinarith [hw.1]
      have h2 : (k + 2) * N + t < (M + 1) * N := by nlinarith [hw.2]
      exact ⟨h1, h2⟩
  | .identity _, k, hw, hk => by
      simp only [Expr.addresses, List.length_cons, List.length_nil] at hk
      show (k + 1) * N + _ < (M + 1) * N
      nlinarith [show _ < N from hw]
  | .cup _, k, hw, hk => by
      simp only [Expr.addresses, List.length_cons, List.length_nil] at hk
      show (k + 1) * N + _ < (M + 1) * N
      nlinarith [show _ < N from hw]
  | .cap _, k, hw, hk => by
      simp only [Expr.addresses, List.length_cons, List.length_nil] at hk
      show (k + 1) * N + _ < (M + 1) * N
      nlinarith [show _ < N from hw]
  | .comp f g, k, hw, hk => by
      simp only [Expr.addresses, List.length_append] at hk
      refine ⟨respellFrom_within N M f k hw.1 (by omega), respellFrom_within N M g _ hw.2 ?_⟩
      rw [respellFrom_fst]
      omega
  | .tensor f g, k, hw, hk => by
      simp only [Expr.addresses, List.length_append] at hk
      refine ⟨respellFrom_within N M f k hw.1 (by omega), respellFrom_within N M g _ hw.2 ?_⟩
      rw [respellFrom_fst]
      omega

section Rel

variable {ws ws' : WordProgram}

/-- Recipes of one shape read one list of coupon labels. -/
theorem RespellRel.labels : ∀ {r r' : SymPlGH.Record.Direct.Expr}, RespellRel ws ws' r r' → r'.labels = r.labels
  | .coupon _ _ _, .coupon _ _ _, h => by rw [h.1]; rfl
  | .identity _, .identity _, _ => rfl
  | .cup _, .cup _, _ => rfl
  | .cap _, .cap _, _ => rfl
  | .comp _ _, .comp _ _, h => by simp only [Expr.labels, RespellRel.labels h.1, RespellRel.labels h.2]
  | .tensor _ _, .tensor _ _, h => by simp only [Expr.labels, RespellRel.labels h.1, RespellRel.labels h.2]

/-- Every word read by a recipe of one shape is a word read by the other. -/
theorem RespellRel.words : ∀ {r r' : SymPlGH.Record.Direct.Expr}, RespellRel ws ws' r r' →
    ∀ w' ∈ r'.addresses, ∃ w ∈ r.addresses, ws'.word w' = ws.word w
  | .coupon _ s t, .coupon _ _ _, h, w', hw' => by
      simp only [Expr.addresses, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact ⟨s, by simp [Expr.addresses], h.2.1.word⟩
      · exact ⟨t, by simp [Expr.addresses], h.2.2.word⟩
  | .identity w, .identity _, h, w', hw' => by
      simp only [Expr.addresses, List.mem_singleton] at hw'
      exact ⟨w, by simp [Expr.addresses], hw' ▸ h.word⟩
  | .cup w, .cup _, h, w', hw' => by
      simp only [Expr.addresses, List.mem_singleton] at hw'
      exact ⟨w, by simp [Expr.addresses], hw' ▸ h.word⟩
  | .cap w, .cap _, h, w', hw' => by
      simp only [Expr.addresses, List.mem_singleton] at hw'
      exact ⟨w, by simp [Expr.addresses], hw' ▸ h.word⟩
  | .comp _ _, .comp _ _, h, w', hw' => by
      rcases List.mem_append.mp hw' with hw' | hw'
      · obtain ⟨w, hw, e⟩ := RespellRel.words h.1 w' hw'
        exact ⟨w, List.mem_append_left _ hw, e⟩
      · obtain ⟨w, hw, e⟩ := RespellRel.words h.2 w' hw'
        exact ⟨w, List.mem_append_right _ hw, e⟩
  | .tensor _ _, .tensor _ _, h, w', hw' => by
      rcases List.mem_append.mp hw' with hw' | hw'
      · obtain ⟨w, hw, e⟩ := RespellRel.words h.1 w' hw'
        exact ⟨w, List.mem_append_left _ hw, e⟩
      · obtain ⟨w, hw, e⟩ := RespellRel.words h.2 w' hw'
        exact ⟨w, List.mem_append_right _ hw, e⟩

/-- Recipes of one shape have sources and targets of one length. -/
theorem RespellRel.lens : ∀ {r r' : SymPlGH.Record.Direct.Expr}, RespellRel ws ws' r r' →
    r'.srcLen ws' = r.srcLen ws ∧ r'.tgtLen ws' = r.tgtLen ws
  | .coupon _ _ _, .coupon _ _ _, h => by simp only [Expr.srcLen, Expr.tgtLen, h.2.1.word, h.2.2.word]; simp
  | .identity _, .identity _, h => by simp only [Expr.srcLen, Expr.tgtLen, h.word]; simp
  | .cup _, .cup _, h => by simp only [Expr.srcLen, Expr.tgtLen, h.word]; simp
  | .cap _, .cap _, h => by simp only [Expr.srcLen, Expr.tgtLen, h.word]; simp
  | .comp _ _, .comp _ _, h => ⟨(RespellRel.lens h.1).1, (RespellRel.lens h.2).2⟩
  | .tensor _ _, .tensor _ _, h => by
      simp only [Expr.srcLen, Expr.tgtLen, (RespellRel.lens h.1).1, (RespellRel.lens h.1).2, (RespellRel.lens h.2).1,
        (RespellRel.lens h.2).2]
      simp

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **Recipes of one shape have one strand structure.** -/
theorem RespellRel.conn : ∀ {r r' : SymPlGH.Record.Direct.Expr}, RespellRel ws ws' r r' →
    ∀ a b, r'.Conn ws' listOne tsrc a b ↔ r.Conn ws listOne tsrc a b
  | .coupon _ _ _, .coupon _ _ _, h, a, b => by
      obtain ⟨rfl, hs, ht⟩ := h
      simp only [Expr.Conn, hs.word, ht.word]
  | .identity _, .identity _, h, a, b => by simp only [Expr.Conn, h.word]
  | .cup _, .cup _, h, a, b => by simp only [Expr.Conn, h.word]
  | .cap _, .cap _, h, a, b => by simp only [Expr.Conn, h.word]
  | .comp _ _, .comp _ _, h, a, b => by
      simp only [Expr.Conn, RespellRel.conn h.1, RespellRel.conn h.2]
  | .tensor _ _, .tensor _ _, h, a, b => by
      simp only [Expr.Conn, RespellRel.conn h.1, RespellRel.conn h.2, (RespellRel.lens h.1).1,
        (RespellRel.lens h.1).2]

/-- Recipes of one shape continue their letters at most once together. -/
theorem RespellRel.tables_once : ∀ {r r' : SymPlGH.Record.Direct.Expr}, RespellRel ws ws' r r' →
    (r'.TablesOnce ws' listOne tsrc ↔ r.TablesOnce ws listOne tsrc)
  | .coupon _ _ _, .coupon _ _ _, h => by
      obtain ⟨rfl, hs, ht⟩ := h
      simp only [Expr.TablesOnce, hs.word, ht.word]
  | .identity _, .identity _, _ => Iff.rfl
  | .cup _, .cup _, _ => Iff.rfl
  | .cap _, .cap _, _ => Iff.rfl
  | .comp _ _, .comp _ _, h => by simp only [Expr.TablesOnce, RespellRel.tables_once h.1, RespellRel.tables_once h.2]
  | .tensor _ _, .tensor _ _, h => by simp only [Expr.TablesOnce, RespellRel.tables_once h.1, RespellRel.tables_once h.2]

/-- **Recipes of one shape are typed by one labelling of their occurrences.** -/
theorem RespellRel.label_typed_occ : ∀ {r r' : SymPlGH.Record.Direct.Expr}, RespellRel ws ws' r r' →
    ∀ lab : List Bool → List LabelSeg, (r'.LabelTypedOcc lab ws' listOne tsrc ↔ r.LabelTypedOcc lab ws listOne tsrc) ∧
      r'.lblSrcOcc lab = r.lblSrcOcc lab ∧ r'.lblTgtOcc lab = r.lblTgtOcc lab
  | .coupon _ _ _, .coupon _ _ _, h, lab => by
      obtain ⟨rfl, hs, ht⟩ := h
      exact ⟨by simp only [Expr.LabelTypedOcc, hs.word, ht.word], rfl, rfl⟩
  | .identity _, .identity _, h, lab => ⟨by simp only [Expr.LabelTypedOcc, h.word], rfl, rfl⟩
  | .cup _, .cup _, h, lab => ⟨by simp only [Expr.LabelTypedOcc, h.word], rfl, rfl⟩
  | .cap _, .cap _, h, lab => ⟨by simp only [Expr.LabelTypedOcc, h.word], rfl, rfl⟩
  | .comp _ _, .comp _ _, h, lab => by
      obtain ⟨f1, f2, f3⟩ := RespellRel.label_typed_occ h.1 fun π => lab (false :: π)
      obtain ⟨g1, g2, g3⟩ := RespellRel.label_typed_occ h.2 fun π => lab (true :: π)
      refine ⟨?_, f2, g3⟩
      simp only [Expr.LabelTypedOcc, f1, g1, f3, g2]
  | .tensor _ _, .tensor _ _, h, lab => by
      obtain ⟨f1, f2, f3⟩ := RespellRel.label_typed_occ h.1 fun π => lab (false :: π)
      obtain ⟨g1, g2, g3⟩ := RespellRel.label_typed_occ h.2 fun π => lab (true :: π)
      refine ⟨?_, ?_, ?_⟩
      · simp only [Expr.LabelTypedOcc, f1, g1]
      · simp only [Expr.lblSrcOcc, f2, g2]
      · simp only [Expr.lblTgtOcc, f3, g3]

/-- A recipe of the shape of an owner form `J (ω_B ⊗ ω_A)` has that form. -/
theorem RespellRel.comp_tensor {vb va J r' : SymPlGH.Record.Direct.Expr}
    (h : RespellRel ws ws' (.comp (.tensor vb va) J) r') : ∃ vb' va' J', r' = .comp (.tensor vb' va') J' ∧
      RespellRel ws ws' vb vb' ∧ RespellRel ws ws' va va' ∧ RespellRel ws ws' J J' := by
  rcases r' with _ | _ | _ | _ | ⟨f', J'⟩ | _ <;> try exact (h : False).elim
  rcases f' with _ | _ | _ | _ | _ | ⟨vb', va'⟩ <;> try exact (h.1 : False).elim
  exact ⟨vb', va', J', rfl, h.1.1, h.1.2, h.2⟩

/-- **A factor of the shape of an open factor is an open factor.** -/
theorem RespellRel.open_factor {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {s : Bool}
    {e e' : SymPlGH.Record.Direct.Expr} (h : RespellRel ws ws' e e') (he : T.OpenFactor ws s e) :
    T.OpenFactor ws' s e' := by
  rcases he with (⟨w, rfl, hw⟩ | ⟨l, hl, x, y, rfl⟩) | ⟨w, rfl⟩
  · rcases e' with _ | w' | _ | _ | _ | _ <;> try exact (h : False).elim
    exact Or.inl (Or.inl ⟨w', rfl, (CopyRel.word h).trans hw⟩)
  · rcases e' with ⟨l', x', y'⟩ | _ | _ | _ | _ | _ <;> try exact (h : False).elim
    exact Or.inl (Or.inr ⟨l', h.1 ▸ hl, x', y', rfl⟩)
  · rcases e' with _ | _ | w' | _ | _ | _ <;> try exact (h : False).elim
    exact Or.inr ⟨w', rfl⟩

/-- **A recipe of the shape of an owner in the owner form is in the owner form.** -/
theorem RespellRel.ownerForm {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {r r' : SymPlGH.Record.Direct.Expr}
    (h : RespellRel ws ws' r r') (hf : T.OwnerForm ws r) : T.OwnerForm ws' r' := by
  obtain ⟨vb, va, J, rfl, hb, ha, nat⟩ := hf
  obtain ⟨vb', va', J', rfl, hvb, hva, hJ⟩ := RespellRel.comp_tensor h
  refine ⟨vb', va', J', rfl, hvb.open_factor T hb, hva.open_factor T ha, fun s => ?_⟩
  rw [(RespellRel.src_tgt hJ).1, (RespellRel.src_tgt hJ).2, RespellRel.eval T.alphabet hJ]
  exact nat s

end Rel

/-! ### The word occurrences of a recipe -/

/-- **The paths of the word occurrences of a recipe**, left to right (`addrAt`). -/
def occPaths : SymPlGH.Record.Direct.Expr → List (List Bool)
  | .coupon _ _ _ => [[false], [true]]
  | .identity _ => [[]]
  | .cup _ => [[]]
  | .cap _ => [[]]
  | .comp f g => (occPaths f).map (false :: ·) ++ (occPaths g).map (true :: ·)
  | .tensor f g => (occPaths f).map (false :: ·) ++ (occPaths g).map (true :: ·)

/-- The addresses of a recipe are those of its word occurrences. -/
theorem occPaths_addrAt : ∀ r : SymPlGH.Record.Direct.Expr, r.occPaths.map r.addrAt = r.addresses
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by
      rw [occPaths, List.map_append, List.map_map, List.map_map]
      exact congrArg₂ (· ++ ·) (occPaths_addrAt f) (occPaths_addrAt g)
  | .tensor f g => by
      rw [occPaths, List.map_append, List.map_map, List.map_map]
      exact congrArg₂ (· ++ ·) (occPaths_addrAt f) (occPaths_addrAt g)

/-- **The typing at the occurrences reads the labels of the word occurrences only.** -/
theorem labelTypedOcc_congr_paths (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) :
    ∀ (r : SymPlGH.Record.Direct.Expr) (lab lab' : List Bool → List LabelSeg), (∀ π ∈ r.occPaths, lab π = lab' π) →
      (r.LabelTypedOcc lab ws listOne tsrc ↔ r.LabelTypedOcc lab' ws listOne tsrc) ∧
        r.lblSrcOcc lab = r.lblSrcOcc lab' ∧ r.lblTgtOcc lab = r.lblTgtOcc lab'
  | .coupon _ _ _, lab, lab', h => by
      have h0 : lab [false] = lab' [false] := h _ (by simp [occPaths])
      have h1 : lab [true] = lab' [true] := h _ (by simp [occPaths])
      exact ⟨by simp only [LabelTypedOcc, h0, h1], by simp only [lblSrcOcc, h0], by simp only [lblTgtOcc, h1]⟩
  | .identity _, lab, lab', h => by
      have h0 : lab [] = lab' [] := h _ (by simp [occPaths])
      exact ⟨by simp only [LabelTypedOcc, h0], by simp only [lblSrcOcc, h0], by simp only [lblTgtOcc, h0]⟩
  | .cup _, lab, lab', h => by
      have h0 : lab [] = lab' [] := h _ (by simp [occPaths])
      exact ⟨by simp only [LabelTypedOcc, h0], rfl, by simp only [lblTgtOcc, h0]⟩
  | .cap _, lab, lab', h => by
      have h0 : lab [] = lab' [] := h _ (by simp [occPaths])
      exact ⟨by simp only [LabelTypedOcc, h0], by simp only [lblSrcOcc, h0], rfl⟩
  | .comp f g, lab, lab', h => by
      obtain ⟨f1, f2, f3⟩ := labelTypedOcc_congr_paths ws listOne tsrc f (fun π => lab (false :: π))
        (fun π => lab' (false :: π)) fun π hπ => h _ (List.mem_append_left _ (List.mem_map.mpr ⟨π, hπ, rfl⟩))
      obtain ⟨g1, g2, g3⟩ := labelTypedOcc_congr_paths ws listOne tsrc g (fun π => lab (true :: π))
        (fun π => lab' (true :: π)) fun π hπ => h _ (List.mem_append_right _ (List.mem_map.mpr ⟨π, hπ, rfl⟩))
      exact ⟨by simp only [LabelTypedOcc, f1, g1, f3, g2], f2, g3⟩
  | .tensor f g, lab, lab', h => by
      obtain ⟨f1, f2, f3⟩ := labelTypedOcc_congr_paths ws listOne tsrc f (fun π => lab (false :: π))
        (fun π => lab' (false :: π)) fun π hπ => h _ (List.mem_append_left _ (List.mem_map.mpr ⟨π, hπ, rfl⟩))
      obtain ⟨g1, g2, g3⟩ := labelTypedOcc_congr_paths ws listOne tsrc g (fun π => lab (true :: π))
        (fun π => lab' (true :: π)) fun π hπ => h _ (List.mem_append_right _ (List.mem_map.mpr ⟨π, hπ, rfl⟩))
      exact ⟨by simp only [LabelTypedOcc, f1, g1], by simp only [lblSrcOcc, f2, g2], by simp only [lblTgtOcc, f3, g3]⟩

end Expr

/-! ## The respelled state -/

/-- **The owner recipes of a list of nodes respelled** from the occurrence `k` on, with the next occurrence. -/
def respellNodes (N : ℕ) : ℕ → List MacroVertex → ℕ × List MacroVertex
  | k, [] => (k, [])
  | k, v :: vs =>
      match v.1 with
      | .inl _ =>
          let r := respellNodes N k vs
          (r.1, v :: r.2)
      | .inr recipe =>
          let x := recipe.respellFrom N k
          let r := respellNodes N x.1 vs
          (r.1, (.inr x.2, v.2) :: r.2)

/-- The word addresses read by the owner recipes of a list of nodes, in order. -/
def ownerAddresses (vs : List MacroVertex) : List ℕ :=
  vs.flatMap fun v => match v.1 with
    | .inl _ => []
    | .inr recipe => recipe.addresses

/-- **The respelled state**: the word program followed by one shifted copy of itself per word occurrence of the owner
recipes, every occurrence reading its copy; the ribbons, the rows, the coupons and the record unchanged. -/
def respellState (p : MacroState) : MacroState :=
  ((respellWords p.1.1 (respellNodes p.1.1.length 0 p.1.2.2).1, p.1.2.1, (respellNodes p.1.1.length 0 p.1.2.2).2),
    p.2)

/-- **A node and its respelling**, in the programs `ws` and `ws'`: the same ports; a coupon node unchanged, an owner
respelled to a recipe of its shape reading words of `ws'`. -/
def RespelledNode (ws ws' : WordProgram) (v v' : MacroVertex) : Prop :=
  v'.2 = v.2 ∧ ((∃ l, v.1 = .inl l ∧ v' = v) ∨
    ∃ recipe recipe', v.1 = .inr recipe ∧ v'.1 = .inr recipe' ∧ Expr.RespellRel ws ws' recipe recipe' ∧
      recipe'.Within ws'.length)

/-- Respelling the nodes uses one new address per owner address. -/
theorem respellNodes_fst (N : ℕ) : ∀ (k : ℕ) (vs : List MacroVertex),
    (respellNodes N k vs).1 = k + (ownerAddresses vs).length
  | k, [] => by simp [respellNodes, ownerAddresses]
  | k, v :: vs => by
      rcases hv : v.1 with l | recipe
      · simp only [respellNodes, hv, ownerAddresses, List.flatMap_cons, List.nil_append]
        exact respellNodes_fst N k vs
      · simp only [respellNodes, hv, ownerAddresses, List.flatMap_cons, List.length_append]
        rw [respellNodes_fst N _ vs, Expr.respellFrom_fst]
        simp only [ownerAddresses]
        omega

/-- **The `j`-th owner occurrence of the respelled nodes reads the copy `k + j` of its word.** -/
theorem ownerAddresses_respellNodes (N : ℕ) : ∀ (k : ℕ) (vs : List MacroVertex),
    ownerAddresses (respellNodes N k vs).2 = (ownerAddresses vs).mapIdx fun i a => (k + i + 1) * N + a
  | k, [] => by simp [respellNodes, ownerAddresses]
  | k, v :: vs => by
      rcases hv : v.1 with l | recipe
      · simp only [respellNodes, hv, ownerAddresses, List.flatMap_cons, List.nil_append]
        exact ownerAddresses_respellNodes N k vs
      · simp only [respellNodes, hv, ownerAddresses, List.flatMap_cons, List.mapIdx_append]
        rw [Expr.addresses_respellFrom]
        have ih := ownerAddresses_respellNodes N (Expr.respellFrom N k recipe).1 vs
        simp only [ownerAddresses] at ih
        rw [ih, Expr.respellFrom_fst]
        congr 1
        refine List.mapIdx_eq_mapIdx_iff.mpr fun i _ => ?_
        ring_nf

/-- **The respelled nodes are the respellings of the nodes**, when the owner recipes read words of the program and
the copies reach every occurrence. -/
theorem respellNodes_rel (ws : WordProgram) (M : ℕ) : ∀ (k : ℕ) (vs : List MacroVertex),
    (∀ v ∈ vs, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) → k + (ownerAddresses vs).length ≤ M →
    List.Forall₂ (RespelledNode ws (respellWords ws M)) vs (respellNodes ws.length k vs).2
  | k, [], _, _ => by simp [respellNodes]
  | k, v :: vs, hw, hk => by
      have hw' : ∀ u ∈ vs, ∀ recipe, u.1 = .inr recipe → recipe.Within ws.length :=
        fun u hu => hw u (List.mem_cons_of_mem _ hu)
      rcases hv : v.1 with l | recipe
      · simp only [respellNodes, hv]
        simp only [ownerAddresses, List.flatMap_cons, hv, List.nil_append] at hk
        exact List.Forall₂.cons ⟨rfl, Or.inl ⟨l, hv, rfl⟩⟩ (respellNodes_rel ws M k vs hw' hk)
      · simp only [respellNodes, hv]
        simp only [ownerAddresses, List.flatMap_cons, hv, List.length_append] at hk
        have hwv := hw v List.mem_cons_self recipe hv
        refine List.Forall₂.cons ⟨rfl, Or.inr ⟨recipe, _, hv, rfl,
          Expr.respellRel_respellFrom ws M recipe k hwv (by omega), ?_⟩⟩ (respellNodes_rel ws M _ vs hw' ?_)
        · rw [length_respellWords]
          exact Expr.respellFrom_within ws.length M recipe k hwv (by omega)
        · rw [Expr.respellFrom_fst]
          unfold ownerAddresses
          omega

/-- A relation between two lists relates every element of the second to an element of the first. -/
theorem exists_rel_of_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, _, hb => absurd hb List.not_mem_nil
  | a :: _, _, .cons h t, b, hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a, List.mem_cons_self, h⟩
      · obtain ⟨a', ha', h'⟩ := exists_rel_of_mem_right t b hb
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- A relation between two lists relates every element of the first to an element of the second. -/
theorem exists_rel_of_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | _, _, .nil, _, ha => absurd ha List.not_mem_nil
  | _, b :: _, .cons h t, a, ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨b, List.mem_cons_self, h⟩
      · obtain ⟨b', hb', h'⟩ := exists_rel_of_mem_left t a ha
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

section State

variable (p : MacroState)

/-- The respelled state extends the words. -/
theorem respellState_words : ∃ extra, (respellState p).1.1 = p.1.1 ++ extra :=
  respellWords_prefix p.1.1 _

/-- The respelled state keeps the ribbons. -/
theorem respellState_ribbons : (respellState p).1.2.1 = p.1.2.1 := rfl

/-- **The nodes of the respelled state are the respellings of the nodes of the state**, when the owner recipes read
words of the program. -/
theorem respellState_nodes (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length) :
    List.Forall₂ (RespelledNode p.1.1 (respellState p).1.1) p.1.2.2 (respellState p).1.2.2 :=
  respellNodes_rel p.1.1 _ 0 p.1.2.2 hwf (by rw [respellNodes_fst])

/-- The nodes of the respelled state have the ports of the nodes of the state. -/
theorem respellState_snd (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length) :
    (respellState p).1.2.2.map Prod.snd = p.1.2.2.map Prod.snd :=
  (map_eq_of_forall₂ ((respellState_nodes p hwf).imp fun _ _ h => h.1.symm)).symm

/-- **The ribbons of the respelled state read the words they read in the state**, when the ribbons read words of the
program. -/
theorem respellState_macroWord (haddr : ∀ r ∈ p.1.2.1, r.2 < p.1.1.length) (e : ℕ) :
    macroWord (respellState p).1 e = macroWord p.1 e := by
  obtain ⟨extra, hx⟩ := respellState_words p
  show (respellState p).1.1.word ((p.1.2.1.lookup e).getD 0) = p.1.1.word ((p.1.2.1.lookup e).getD 0)
  rw [hx]
  rcases hl : p.1.2.1.lookup e with _ | a
  · rcases Nat.eq_zero_or_pos p.1.1.length with h0 | h0
    · have hz : (respellState p).1.1.length = 0 := by
        show (respellWords p.1.1 _).length = 0
        rw [length_respellWords, h0, Nat.mul_zero]
      rw [hx, List.length_append, h0, Nat.zero_add] at hz
      rw [List.eq_nil_of_length_eq_zero hz, List.append_nil]
    · exact WordProgram.word_append _ _ h0
  · exact WordProgram.word_append _ _ (haddr (e, a) (mem_of_lookup hl))

/-- **Distinct occurrences of the owner recipes of the respelled state read distinct addresses**, when the owner recipes
read words of the program. -/
theorem respellState_addresses_nodup
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length) :
    (ownerAddresses (respellState p).1.2.2).Nodup := by
  show (ownerAddresses (respellNodes p.1.1.length 0 p.1.2.2).2).Nodup
  rw [ownerAddresses_respellNodes]
  have hlt : ∀ a ∈ ownerAddresses p.1.2.2, a < p.1.1.length := by
    intro a ha
    obtain ⟨v, hv, ha⟩ := List.mem_flatMap.mp ha
    rcases hv1 : v.1 with l | recipe
    · rw [hv1] at ha
      exact absurd ha List.not_mem_nil
    · rw [hv1] at ha
      exact addresses_lt _ recipe (hwf v hv recipe hv1) a ha
  refine List.Pairwise.imp (fun h => ne_of_lt h) (List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_)
  simp only [List.getElem_mapIdx]
  have hai := hlt _ (List.getElem_mem (by simpa using hi))
  have : (0 + i + 1 + 1) * p.1.1.length ≤ (0 + j + 1) * p.1.1.length := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **The respelled state has the value of the state**, when the owner recipes read words of the program. -/
theorem respellState_netValue {K : Type} [CommRing K] (A : Alphabet K) (word : ℕ → Word) (names : List ℕ)
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length) :
    netValue A (respellState p).1.1 word names (respellState p).1.2.2 = netValue A p.1.1 word names p.1.2.2 := by
  unfold netValue
  congr 1
  funext c
  congr 1
  refine (map_eq_of_forall₂ ((respellState_nodes p hwf).imp fun v v' h => ?_)).symm
  obtain ⟨h2, ⟨l, hl, hvv⟩ | ⟨recipe, r', hv, hv', hrel, -⟩⟩ := h
  · rw [hvv]
    simp only [vertexTensor, hl]
  · unfold vertexTensor
    rw [hv, hv', h2]
    show recipe.eval A p.1.1 _ _ = r'.eval A (respellState p).1.1 _ _
    rw [hrel.eval A]

/-- **The respelled drawing is a closed planar network** when the drawing is one. -/
theorem respellState_wellFormed (wf : p.1.WellFormed) : (respellState p).1.WellFormed := by
  have hrel := respellState_nodes p wf.recipes
  refine ⟨wf.names, fun v' hv' port hport => ?_, fun e he => ?_, fun r hr => ?_, fun v' hv' r' hr' => ?_⟩
  · obtain ⟨v, hv, h2, -⟩ := exists_rel_of_mem_right hrel v' hv'
    rw [h2] at hport
    exact wf.ports v hv port hport
  · show (Macro.portNames (respellState p).1).count e = 2
    rw [Macro.portNames_eq_of_snd (respellState_snd p wf.recipes)]
    exact wf.twice e he
  · show r.2 < (respellWords p.1.1 _).length
    rw [length_respellWords]
    have := wf.addresses r hr
    nlinarith
  · obtain ⟨v, -, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', -, hr'', -, hw⟩⟩ := exists_rel_of_mem_right hrel v' hv'
    · rw [hvv, hl] at hr'
      exact absurd hr' Sum.inl_ne_inr
    · rw [hr''] at hr'
      rw [← Sum.inr.inj hr']
      exact hw

/-- The letter positions of the respelled drawing are those of the drawing. -/
theorem respellState_drawingPositions (haddr : ∀ r ∈ p.1.2.1, r.2 < p.1.1.length) :
    drawingPositions (respellState p).1 = drawingPositions p.1 := by
  have hmw : macroWord (respellState p).1 = macroWord p.1 := funext (respellState_macroWord p haddr)
  unfold drawingPositions
  rw [hmw, respellState_ribbons]

/-- The ports of the respelled drawing are those of the drawing. -/
theorem respellState_ports (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length) :
    (respellState p).1.2.2.flatMap Prod.snd = p.1.2.2.flatMap Prod.snd := by
  show ((respellState p).1.2.2.map Prod.snd).flatten = (p.1.2.2.map Prod.snd).flatten
  rw [respellState_snd p hwf]

/-- The labels of the ports of the respelled state are those of the state. -/
theorem respellState_portLabels : portLabels (respellState p) = portLabels p := rfl

/-- The letters of the ports of the respelled state are those of the state. -/
theorem respellState_portPlaces (haddr : ∀ r ∈ p.1.2.1, r.2 < p.1.1.length) :
    portPlaces (respellState p) = portPlaces p := by
  have hmw : macroWord (respellState p).1 = macroWord p.1 := funext (respellState_macroWord p haddr)
  funext q
  unfold portPlaces
  rw [hmw]

end State

/-! ## The respelled terminal state -/

section Terminal

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (p : MacroState)

/-- **The respelled final state is a final state** (Lemmas 14.23 and 14.34), when the island probes read words of the
program: the drawing, its map and its nesting record, the words of the ribbons, the coupons, the record and the probes
are those of the state, and every owner is respelled to a recipe of its shape (`Expr.RespellRel`). -/
theorem respellState_terminal (h : TerminalState T p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) :
    TerminalState T (respellState p) := by
  have wf := h.wellFormed
  have hrel := respellState_nodes p wf.recipes
  have hmw : macroWord (respellState p).1 = macroWord p.1 := funext (respellState_macroWord p wf.addresses)
  obtain ⟨extra, hx⟩ := respellState_words p
  refine ⟨respellState_wellFormed p wf, ?_, fun e he a ha => ?_, fun v' hv' => ?_, fun v' hv' hl' => ?_,
    fun v' hv' r' hr' => ?_, fun q hq => ?_, h.wiring, fun e he => ?_, ?_⟩
  · exact Macro.isPlaneDrawing_of_toMap (Macro.toMap_eq_of_snd (respellState_snd p wf.recipes).symm) h.plane
  · rw [hmw] at ha
    exact h.oldLetters e he a ha
  · obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r', hr, hr', hrr, -⟩⟩ := exists_rel_of_mem_right hrel v' hv'
    · rw [hvv]
      rcases h.oldNodes v hv with ⟨l', hl', e⟩ | ⟨r0, e, -⟩
      · exact Or.inl ⟨l', hl', e⟩
      · exact absurd (hl.symm.trans e) Sum.inl_ne_inr
    · rcases h.oldNodes v hv with ⟨l', -, e⟩ | ⟨r0, e, hlab, hw⟩
      · exact absurd (hr.symm.trans e) Sum.inr_ne_inl
      · rw [hr] at e
        rw [← Sum.inr.inj e] at hlab hw
        refine Or.inr ⟨r', hr', fun l hl => hlab l (hrr.labels ▸ hl), fun w' hw' a ha => ?_⟩
        obtain ⟨w, hw0, e'⟩ := hrr.words w' hw'
        rw [e'] at ha
        exact hw w hw0 a ha
  · obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r', hr, hr', -, -⟩⟩ := exists_rel_of_mem_right hrel v' hv'
    · rw [hvv]
      have hns : nodeState T.alphabet (respellState p).1.1 (macroWord p.1) v =
          nodeState T.alphabet p.1.1 (macroWord p.1) v := by
        simp only [nodeState, hl]
      rcases h.natural v hv ⟨l, hl⟩ with hn | hn | hn
      · refine Or.inl fun s => ?_
        rw [hmw, hns]
        exact hn s
      · exact Or.inr (Or.inl hn)
      · exact Or.inr (Or.inr hn)
    · obtain ⟨l', hl'⟩ := hl'
      exact absurd (hr'.symm.trans hl') Sum.inr_ne_inl
  · obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrr, -⟩⟩ := exists_rel_of_mem_right hrel v' hv'
    · rw [hvv, hl] at hr'
      exact absurd hr' Sum.inl_ne_inr
    · rw [hr''] at hr'
      rw [← Sum.inr.inj hr']
      exact hrr.ownerForm T (h.normalForm v hv recipe hr)
  · obtain ⟨hlab, hw⟩ := h.probes q hq
    refine ⟨hlab, fun w hw' a ha => ?_⟩
    rw [hx, WordProgram.word_append _ _ (addresses_lt _ q (hprobes q hq) w hw')] at ha
    exact hw w hw' a ha
  · rw [respellState_ports p wf.recipes]
    exact h.opposite e he
  · obtain ⟨W, hW, hrep⟩ := h.history
    exact ⟨W, hW, fun e he => by rw [hmw]; exact hrep e he⟩

end Terminal

/-! ## The labels of the respelled state -/

/-- A key listed once looks up its value. -/
theorem lookup_of_mem_keys_nodup {β : Type} : ∀ {l : List (ℕ × β)} {a : ℕ} {b : β}, (a, b) ∈ l →
    (l.map Prod.fst).Nodup → l.lookup a = some b
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | (k, c) :: l, a, b, h, hnd => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h with e | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp [List.lookup]
      · have hak : a ≠ k := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(a, b), h, rfl⟩)
        simp only [List.lookup, beq_false_of_ne hak]
        exact lookup_of_mem_keys_nodup h hnd.2

section Labels

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The chosen labelling of the word occurrences of a node**: for an owner, one typing its recipe by the labels of its
ports (`OwnerTyped`), when there is one. -/
def ownerOccLabels (q : MacroState) (v : MacroVertex) : List Bool → List LabelSeg :=
  match v.1 with
  | .inl _ => fun _ => []
  | .inr recipe => Classical.epsilon fun lab => recipe.LabelTypedOcc lab q.1.1 listOne tsrc ∧
      recipe.lblSrcOcc lab = [] ∧ recipe.lblTgtOcc lab = v.2.flatMap (portLabels q)

/-- **The labels of the word occurrences of the owners at their addresses.** -/
def ownerAddrLabels (q : MacroState) : List (ℕ × List LabelSeg) :=
  q.1.2.2.flatMap fun v => match v.1 with
    | .inl _ => []
    | .inr recipe => recipe.occPaths.map fun π => (recipe.addrAt π, ownerOccLabels listOne tsrc q v π)

/-- The owner occurrence labels type every owner recipe. -/
theorem ownerOccLabels_spec {q : MacroState} (h : OwnerLabels listOne tsrc q) {v : MacroVertex} (hv : v ∈ q.1.2.2)
    {recipe : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr recipe) :
    recipe.LabelTypedOcc (ownerOccLabels listOne tsrc q v) q.1.1 listOne tsrc ∧
      recipe.lblSrcOcc (ownerOccLabels listOne tsrc q v) = [] ∧
        recipe.lblTgtOcc (ownerOccLabels listOne tsrc q v) = v.2.flatMap (portLabels q) := by
  unfold ownerOccLabels
  rw [hr]
  exact Classical.epsilon_spec (h v hv recipe hr)

/-- The addresses of the labels of the occurrences are the addresses of the owners. -/
theorem ownerAddrLabels_fst (q : MacroState) :
    (ownerAddrLabels listOne tsrc q).map Prod.fst = ownerAddresses q.1.2.2 := by
  unfold ownerAddrLabels ownerAddresses
  rw [List.map_flatMap]
  refine List.flatMap_congr fun v _ => ?_
  rcases hv : v.1 with l | recipe
  · rfl
  · simp only [List.map_map]
    exact Expr.occPaths_addrAt recipe

/-- **Owners reading distinct addresses at distinct word occurrences are typed by one labelling of the addresses**: at
every address, the labels of the occurrence that reads it. -/
theorem ownerLabels_addr {q : MacroState} (h : OwnerLabels listOne tsrc q) (hnd : (ownerAddresses q.1.2.2).Nodup) :
    ∃ lab : ℕ → List LabelSeg, ∀ v ∈ q.1.2.2, ∀ recipe, v.1 = .inr recipe →
      recipe.LabelTyped lab q.1.1 listOne tsrc ∧ recipe.lblSrc lab = [] ∧
        recipe.lblTgt lab = v.2.flatMap (portLabels q) := by
  refine ⟨fun b => ((ownerAddrLabels listOne tsrc q).lookup b).getD [], fun v hv recipe hr => ?_⟩
  have hpath : ∀ π ∈ recipe.occPaths, ((ownerAddrLabels listOne tsrc q).lookup (recipe.addrAt π)).getD [] =
      ownerOccLabels listOne tsrc q v π := by
    intro π hπ
    have hmem : (recipe.addrAt π, ownerOccLabels listOne tsrc q v π) ∈ ownerAddrLabels listOne tsrc q := by
      refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
      rw [hr]
      exact List.mem_map.mpr ⟨π, hπ, rfl⟩
    rw [lookup_of_mem_keys_nodup hmem (by rw [ownerAddrLabels_fst]; exact hnd)]
    rfl
  obtain ⟨e1, e2, e3⟩ := Expr.labelTypedOcc_congr_paths q.1.1 listOne tsrc recipe _ _ hpath
  obtain ⟨t1, t2, t3⟩ := ownerOccLabels_spec listOne tsrc h hv hr
  refine ⟨?_, ?_, ?_⟩
  · rw [← Expr.labelTypedOcc_addr]
    exact e1.mpr t1
  · rw [← Expr.lblSrcOcc_addr]
    exact e2.trans t2
  · rw [← Expr.lblTgtOcc_addr]
    exact e3.trans t3

variable (p : MacroState)

/-- **The owners of the respelled state are typed at their occurrences** (`OwnerLabels`) when the owners of the state
are, and read words of the program. -/
theorem ownerLabels_respellState
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length)
    (h : OwnerLabels listOne tsrc p) : OwnerLabels listOne tsrc (respellState p) := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, h2, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    rw [← Sum.inr.inj hr']
    obtain ⟨lab, hT, hs, ht⟩ := h v hv recipe hr
    obtain ⟨e1, e2, e3⟩ := hrel.label_typed_occ listOne tsrc lab
    exact ⟨lab, e1.mpr hT, e2.trans hs, by rw [e3, ht, h2, respellState_portLabels]⟩

/-- **The owners of the respelled state are typed by one labelling of the addresses** (Lemma 14.34: every owner recipe
is typed by its segments, from the empty word to its ports), when the owners of the state are typed at their occurrences
and read words of the program: distinct occurrences of the respelled owners read distinct addresses. -/
theorem respellState_ownerLabels
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length)
    (h : OwnerLabels listOne tsrc p) :
    ∃ lab : ℕ → List LabelSeg, ∀ v ∈ (respellState p).1.2.2, ∀ recipe, v.1 = .inr recipe →
      recipe.LabelTyped lab (respellState p).1.1 listOne tsrc ∧ recipe.lblSrc lab = [] ∧
        recipe.lblTgt lab = v.2.flatMap (portLabels (respellState p)) :=
  ownerLabels_addr listOne tsrc (ownerLabels_respellState listOne tsrc p hwf h) (respellState_addresses_nodup p hwf)

/-- **The tables of the respelled owners continue every letter at most once** when those of the owners do. -/
theorem respellState_tablesOnce
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length)
    (h : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.TablesOnce p.1.1 listOne tsrc) :
    ∀ v ∈ (respellState p).1.2.2, ∀ recipe, v.1 = .inr recipe →
      recipe.TablesOnce (respellState p).1.1 listOne tsrc := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    rw [← Sum.inr.inj hr']
    exact (hrel.tables_once listOne tsrc).mpr (h v hv recipe hr)

end Labels

section Components

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState)

/-- A place is old in the respelled state exactly when it is old in the state. -/
theorem respellState_oldPlace (haddr : ∀ r ∈ p.1.2.1, r.2 < p.1.1.length) (x : ℕ × ℕ) :
    OldPlace T (respellState p) x ↔ OldPlace T p x := by
  unfold OldPlace
  rw [respellState_macroWord p haddr]

/-- **A node and its respelling pass the same letters.** -/
theorem respellState_passesAt (haddr : ∀ r ∈ p.1.2.1, r.2 < p.1.1.length) {v v' : MacroVertex}
    (hv : RespelledNode p.1.1 (respellState p).1.1 v v') (x y : ℕ × ℕ) :
    PassesAt T listOne tsrc (respellState p) v' x y ↔ PassesAt T listOne tsrc p v x y := by
  have hmw : macroWord (respellState p).1 = macroWord p.1 := funext (respellState_macroWord p haddr)
  obtain ⟨h2, ⟨l, hl, hvv⟩ | ⟨recipe, r', hr, hr', hrel, -⟩⟩ := hv
  · rw [hvv]
    unfold PassesAt
    rw [respellState_portPlaces p haddr, hmw]
    constructor
    · rintro (⟨r0, h0, -⟩ | h)
      · exact absurd (hl.symm.trans h0) Sum.inl_ne_inr
      · exact Or.inr h
    · rintro (⟨r0, h0, -⟩ | h)
      · exact absurd (hl.symm.trans h0) Sum.inl_ne_inr
      · exact Or.inr h
  · unfold PassesAt
    rw [respellState_portPlaces p haddr, hmw, h2]
    constructor
    · rintro (⟨r0, h0, j, j', hj, hj', hc⟩ | ⟨yIn, yOut, k, hnode, -⟩)
      · rw [hr'] at h0
        rw [← Sum.inr.inj h0] at hc
        exact Or.inl ⟨recipe, hr, j, j', hj, hj', (hrel.conn listOne tsrc _ _).mp hc⟩
      · exfalso
        rcases hnode with ⟨s, a, b, e⟩ | ⟨g, -, -, e⟩
        · rw [e] at hr'
          exact Sum.inl_ne_inr hr'
        · rw [e] at hr'
          exact Sum.inl_ne_inr hr'
    · rintro (⟨r0, h0, j, j', hj, hj', hc⟩ | ⟨yIn, yOut, k, hnode, -⟩)
      · rw [hr] at h0
        rw [← Sum.inr.inj h0] at hc
        exact Or.inl ⟨r', hr', j, j', hj, hj', (hrel.conn listOne tsrc _ _).mpr hc⟩
      · exfalso
        rcases hnode with ⟨s, a, b, e⟩ | ⟨g, -, -, e⟩
        · rw [e] at hr
          exact Sum.inl_ne_inr hr
        · rw [e] at hr
          exact Sum.inl_ne_inr hr

/-- **The passages of the respelled state are those of the state.** -/
theorem respellState_passes (wf : p.1.WellFormed) (x y : ℕ × ℕ) :
    Passes T listOne tsrc (respellState p) x y ↔ Passes T listOne tsrc p x y := by
  have hrel := respellState_nodes p wf.recipes
  unfold Passes
  rw [respellState_oldPlace T p wf.addresses, respellState_oldPlace T p wf.addresses]
  constructor
  · rintro ⟨hx, hy, v', hv', hp⟩
    obtain ⟨v, hv, hvv⟩ := exists_rel_of_mem_right hrel v' hv'
    exact ⟨hx, hy, v, hv, (respellState_passesAt T listOne tsrc p wf.addresses hvv x y).mp hp⟩
  · rintro ⟨hx, hy, v, hv, hp⟩
    obtain ⟨v', hv', hvv⟩ := exists_rel_of_mem_left hrel v hv
    exact ⟨hx, hy, v', hv', (respellState_passesAt T listOne tsrc p wf.addresses hvv x y).mpr hp⟩

/-- **The places at which the nodes of the respelled state start strands are those of the state.** -/
theorem respellState_nodeStartPlaces (wf : p.1.WellFormed) :
    nodeStartPlaces T listOne tsrc (respellState p) = nodeStartPlaces T listOne tsrc p := by
  unfold nodeStartPlaces
  rw [respellState_portPlaces p wf.addresses, respellState_portLabels]
  refine (congrArg List.flatten (map_eq_of_forall₂ ((respellState_nodes p wf.recipes).imp fun v v' h => ?_))).symm
  obtain ⟨h2, ⟨l, hl, hvv⟩ | ⟨recipe, r', hr, hr', hrel, -⟩⟩ := h
  · rw [hvv]
    simp only [hl]
  · simp only [hr, hr', h2]
    refine congrArg _ (List.filter_congr fun j _ => decide_eq_decide.mpr ?_)
    simp only [h2, hrel.conn listOne tsrc]

/-- **The labels of the respelled state are passage components** when those of the state are. -/
theorem respellState_labelComponents (wf : p.1.WellFormed) (h : LabelComponents T listOne tsrc p) :
    LabelComponents T listOne tsrc (respellState p) := by
  refine ⟨fun x hx y hy hox hoy l hlx hly => ?_, fun x hx y hy hox hoy hxy => ?_⟩
  · rw [respellState_drawingPositions p wf.addresses] at hx hy
    refine Relation.EqvGen.mono (fun a b hab => (respellState_passes T listOne tsrc p wf a b).mpr hab) x y
      (h.1 x hx y hy ((respellState_oldPlace T p wf.addresses x).mp hox)
        ((respellState_oldPlace T p wf.addresses y).mp hoy) l hlx hly)
  · rw [respellState_nodeStartPlaces T listOne tsrc p wf] at hx hy
    exact h.2 x hx y hy ((respellState_oldPlace T p wf.addresses x).mp hox)
      ((respellState_oldPlace T p wf.addresses y).mp hoy) hxy

end Components

end SymPlGH.Record.Direct
