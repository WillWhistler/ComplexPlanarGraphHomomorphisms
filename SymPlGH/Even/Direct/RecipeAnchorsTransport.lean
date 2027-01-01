module

public import SymPlGH.Even.Direct.RecipeAnchorsBounce
public import SymPlGH.Even.Direct.White.WhitePetalFuseNorm

/-!
# The strands of the bent transport

See Lemmas 14.20 and 14.23 (a factor is carried across a word by the transport of its
current, its current legs bent) and Lemma 14.24 (a transport `β_(X,M) : XM → NX` has a
separate position at each of `M`, `N`, where the two strands are terminated).

The bent transport `ReplayTable.tauE`, a map `(M', true) X → X (M, true)`, is spelled `Expr.tauSpell` with one address
for every occurrence of a word. Its strands (`Expr.tauSpell_src_out`, `Expr.tauSpell_word`, `Expr.tauSpell_arg`): the
new current at its source runs through the cap of its output current to the new current `N` inside the transport; the
letter `i` of the travelling word runs from the source through the transport, which continues it, to the target; the
old current at its target runs through the cup of its input current to the current argument `M`. So the bent transport
is fed (`Expr.fed_tauSpell`), its strands from the source reach a start or the target (`Expr.srcOK_tauSpell`), and the
places of its target after the travelling word reach a current argument (`Expr.argTargets_tauSpell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-! ## Spellings and helpers -/

/-- **The bent transport with one address for every occurrence of a word**: the identity of the new current beside the
transport with its input current bent by the cup at `c`, then the cap of the output current at `c'` beside the
identities of the travelling word and of the old current. -/
def tauSpell (m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl : ℕ) : SymPlGH.Record.Direct.Expr :=
  .comp (.tensor (.identity m') (.comp (.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c))
      (.tensor (.coupon tl a b) (.identity m₁))))
    (.tensor (.cap c') (.tensor (.identity x₂) (.tensor (.identity m₂) (.identity e₂))))

/-- No occurrence reads an input letter in a recipe whose coupons are tables of list `1`. -/
theorem not_occIn_of_tables {r : SymPlGH.Record.Direct.Expr} (h : ∀ c ∈ recipeTriples r, listOne c.1 = true)
    (e : (ℕ × ℕ) × Bool) : ¬ OccIn ws listOne r e := by
  rintro ⟨c, hc, hl, -⟩
  rw [h c hc] at hl
  exact absurd hl (by decide)

/-- **The current argument of a transport has no partner**, when the transport continues every output letter but the
first from the input letter before it and has no more outputs than inputs. -/
theorem joinPartner_transport_arg {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hl : listOne tl = true) (htr : ∀ n k j, tsrc tl n k j = if j = 0 then none else some (j - 1))
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (hct : c.1 = tl)
    (hlen : (ws.word c.2.2).length ≤ (ws.word c.2.1).length) {e : (ℕ × ℕ) × Bool} (h1 : e.1.1 = c.2.1)
    (h2 : e.1.2 + 1 = (ws.word c.2.1).length) (h3 : e.2 = true) :
    joinPartner ws listOne tsrc r e = none := by
  rw [joinPartner_insideEnd ws listOne tsrc r hnd c hc e (Or.inr ⟨h1, h3⟩)]
  obtain ⟨l, s, t⟩ := c
  simp only at hct h1 hlen h2
  subst hct
  obtain ⟨⟨a, i⟩, b⟩ := e
  simp only at h1 h2 h3
  subst h1 h3
  have hi : i < (ws.word a).length := by omega
  simp only [joinPartner, hl, ↓reduceIte, Bool.true_eq_false, and_false, false_and, hi, and_self,
    Option.map_eq_none_iff, List.find?_eq_none, List.mem_range, decide_eq_true_eq]
  intro j hj
  rw [htr]
  split_ifs with h0
  · simp
  · simp only [Option.some.injEq]
    omega

/-- The partner of the current argument of a transport is read in any recipe containing the transport. -/
theorem joinPartner_lift_transportArg {r r' : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hnd' : r'.addresses.Nodup) (sub : ∀ c ∈ recipeTriples r, c ∈ recipeTriples r') {m : (ℕ × ℕ) × Bool}
    (hm : TransportArg ws tl r m) : joinPartner ws listOne tsrc r' m = joinPartner ws listOne tsrc r m := by
  obtain ⟨c, hc, -, h1, -, h3⟩ := hm
  rw [joinPartner_insideEnd ws listOne tsrc r' hnd' c (sub c hc) m (Or.inr ⟨h1, h3⟩),
    joinPartner_insideEnd ws listOne tsrc r hnd c hc m (Or.inr ⟨h1, h3⟩)]

/-- **The places of the target from the index `n` on reach current arguments of transports.** -/
def ArgTargets (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (tl : ℕ)
    (r : SymPlGH.Record.Direct.Expr) (n : ℕ) : Prop :=
  ∀ k t, n ≤ k → (tgtEnds ws r)[k]? = some t →
    ∃ m, TransportArg ws tl r m ∧ joinPartner ws listOne tsrc r m = none ∧ EndLinked ws listOne tsrc r t m

/-- The places of the target from the index `n` on reach current arguments, in every spelling. -/
def ArgTargetsRecipe (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (tl : ℕ)
    (r : SymPlGH.Record.Direct.Expr) (n : ℕ) : Prop :=
  ∀ ws' r', WordsRel ws ws' r r' → r'.addresses.Nodup → r'.TablesOnce ws' listOne tsrc → r'.Typed ws' →
    TablesContinue ws' listOne tsrc r' → ArgTargets ws' listOne tsrc tl r' n

/-! ## The strands of the bent transport -/

section Tau

variable {m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ n : ℕ}
  (hnd : (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl).addresses.Nodup)
  (hm' : (ws.word m').length = 1) (hx₁ : (ws.word x₁).length = n) (he₁ : (ws.word e₁).length = 0)
  (hc : (ws.word c).length = 1) (ha : (ws.word a).length = n + 1) (hb : (ws.word b).length = n + 1)
  (hm₁ : (ws.word m₁).length = 1) (hc' : (ws.word c').length = 1) (hx₂ : (ws.word x₂).length = n)
  (hm₂ : (ws.word m₂).length = 1) (he₂ : (ws.word e₂).length = 0)

include hnd in
/-- The addresses of a part of the transition spelling are distinct. -/
theorem tauSpell_nodup_A : (Expr.tensor (.identity m') (.comp (.tensor (.tensor (.identity x₁) (.identity e₁))
    (.cup c)) (.tensor (.coupon tl a b) (.identity m₁)))).addresses.Nodup := (List.nodup_append.mp hnd).1

include hnd in
/-- The addresses of a part of the transition spelling are distinct. -/
theorem tauSpell_nodup_f : (Expr.comp (.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c))
    (.tensor (.coupon tl a b) (.identity m₁))).addresses.Nodup :=
  (List.nodup_append.mp (tauSpell_nodup_A hnd)).2.1

include hnd hm' hb hc' in
/-- **The new current at the source runs to the new current inside the transport**, through the cap of the output
current. -/
theorem tauSpell_src_out :
    EndLinked ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((m', 0), false) ((b, 0), false) := by
  have hA := tauSpell_nodup_A hnd
  have h1 : (tgtEnds ws (Expr.tensor (.identity m') (.comp (.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c))
      (.tensor (.coupon tl a b) (.identity m₁)))))[0]? = some ((m', 0), true) := by
    rw [tgtEnds_tensor_get_left (by rw [length_tgtEnds]; simp [Expr.tgt, hm']), tgtEnds_identity_get (by omega)]
  have h2 : (srcEnds ws (Expr.tensor (.cap c') (.tensor (.identity x₂) (.tensor (.identity m₂) (.identity e₂)))))[0]? =
      some ((c', 0), true) := by
    rw [srcEnds_tensor_get_left (by rw [length_srcEnds]; simp [Expr.src, hc', WordNode.dualWord]),
      srcEnds_cap_get_fst (by omega), hc']
  have h3 : (srcEnds ws (Expr.tensor (.cap c') (.tensor (.identity x₂) (.tensor (.identity m₂) (.identity e₂)))))[1]? =
      some ((c', 0), false) := by
    rw [srcEnds_tensor_get_left (by rw [length_srcEnds]; simp [Expr.src, hc', WordNode.dualWord]),
      srcEnds_cap_get_snd (by omega) (by omega), hc']
  have h4 : (tgtEnds ws (Expr.tensor (.identity m') (.comp (.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c))
      (.tensor (.coupon tl a b) (.identity m₁)))))[1]? = some ((b, 0), true) := by
    rw [tgtEnds_tensor_get_right (by rw [length_tgtEnds]; simp [Expr.tgt, hm']), length_tgtEnds]
    simp only [Expr.tgt, hm', Nat.sub_self]
    rw [tgtEnds_comp]
    rw [tgtEnds_tensor_get_left (by rw [length_tgtEnds]; simp [Expr.tgt, hb]), tgtEnds_coupon_get (by omega)]
  have m1 := endLinked_comp_mid' (listOne := listOne) (tsrc := tsrc) hnd h1 h2
  have m2 := endLinked_comp_mid' (listOne := listOne) (tsrc := tsrc) hnd h4 h3
  exact ((((endLinked_flip ((m', 0), false)).trans' m1).trans' (endLinked_flip ((c', 0), true))).trans'
    m2.symm').trans' (endLinked_flip ((b, 0), true))

include hnd hm' hx₁ he₁ ha hb hc' hx₂ in
/-- **The letter `i` of the travelling word runs from the source to the target**, continued by the transport. -/
theorem tauSpell_word (hl : listOne tl = true) (htr : ∀ n k j, tsrc tl n k j = if j = 0 then none else some (j - 1))
    {i : ℕ} (hi : i < n) :
    EndLinked ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((x₁, i), false) ((x₂, i), true) := by
  have hA := tauSpell_nodup_A hnd
  have hf := tauSpell_nodup_f hnd
  -- across the middle of the bent input
  have k1 : (tgtEnds ws (Expr.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c)))[i]? = some ((x₁, i), true) := by
    rw [tgtEnds_tensor_get_left (by rw [length_tgtEnds]; simp [Expr.tgt, hx₁, he₁]; omega),
      tgtEnds_tensor_get_left (by rw [length_tgtEnds]; simp [Expr.tgt, hx₁]; omega), tgtEnds_identity_get (by omega)]
  have k2 : (srcEnds ws (Expr.tensor (.coupon tl a b) (.identity m₁)))[i]? = some ((a, i), false) := by
    rw [srcEnds_tensor_get_left (by rw [length_srcEnds]; simp [Expr.src, ha]; omega), srcEnds_coupon_get (by omega)]
  have m1 : EndLinked ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((x₁, i), true) ((a, i), false) :=
    ((endLinked_comp_mid' (listOne := listOne) (tsrc := tsrc) hf k1 k2).tensor_right hA).comp_left
  -- the transport continues the input letter `i` to the output letter `i + 1`
  have jp : joinPartner ws listOne tsrc (.coupon tl a b) ((b, i + 1), false) = some ((a, i), true) := by
    have := joinPartner_transport_out (ws := ws) (tsrc := tsrc) (s := a) (t := b) hl (j := i + 1) (by omega)
      (by rw [htr]; simp) (by omega)
    simpa using this
  have m2 : EndLinked ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((a, i), true) ((b, i + 1), false) :=
    ((((endLinked_of_joinPartner jp).tensor_left).comp_right hf).tensor_right hA).comp_left.symm'
  -- across the middle of the transport
  have k3 : (tgtEnds ws (Expr.tensor (.identity m') (.comp (.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c))
      (.tensor (.coupon tl a b) (.identity m₁)))))[i + 2]? = some ((b, i + 1), true) := by
    rw [tgtEnds_tensor_get_right (by rw [length_tgtEnds]; simp [Expr.tgt, hm']), length_tgtEnds]
    simp only [Expr.tgt, hm']
    rw [tgtEnds_comp]
    rw [tgtEnds_tensor_get_left (by rw [length_tgtEnds]; simp [Expr.tgt, hb]; omega),
      show i + 2 - 1 = i + 1 by omega, tgtEnds_coupon_get (by omega)]
  have k4 : (srcEnds ws (.tensor (.cap c') (.tensor (.identity x₂) (.tensor (.identity m₂) (.identity e₂)))))[i + 2]? =
      some ((x₂, i), false) := by
    rw [srcEnds_tensor_get_right (by rw [length_srcEnds]; simp [Expr.src, hc', WordNode.dualWord]), length_srcEnds]
    simp only [Expr.src, hc', WordNode.dualWord, List.length_append, List.length_reverse, List.length_map]
    rw [show i + 2 - (1 + 1) = i by omega,
      srcEnds_tensor_get_left (by rw [length_srcEnds]; simp [Expr.src, hx₂]; omega), srcEnds_identity_get (by omega)]
  have m3 := endLinked_comp_mid' (listOne := listOne) (tsrc := tsrc) hnd k3 k4
  exact (((((endLinked_flip ((x₁, i), false)).trans' m1).trans' (endLinked_flip ((a, i), false))).trans' m2).trans'
    (endLinked_flip ((b, i + 1), false))).trans' (m3.trans' (endLinked_flip ((x₂, i), false)))

include hnd hm' hx₁ he₁ hc ha hb hm₁ hc' hx₂ hm₂ in
/-- **The old current at the target runs to the current argument**, through the cup of the input current. -/
theorem tauSpell_arg :
    EndLinked ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((m₂, 0), true) ((a, n), true) := by
  have hA := tauSpell_nodup_A hnd
  have hf := tauSpell_nodup_f hnd
  have k1 : (srcEnds ws (.tensor (.cap c') (.tensor (.identity x₂) (.tensor (.identity m₂) (.identity e₂)))))[n + 2]? =
      some ((m₂, 0), false) := by
    rw [srcEnds_tensor_get_right (by rw [length_srcEnds]; simp [Expr.src, hc', WordNode.dualWord]), length_srcEnds]
    simp only [Expr.src, hc', WordNode.dualWord, List.length_append, List.length_reverse, List.length_map]
    rw [show n + 2 - (1 + 1) = n by omega,
      srcEnds_tensor_get_right (by rw [length_srcEnds]; simp [Expr.src, hx₂]), length_srcEnds]
    simp only [Expr.src, hx₂, Nat.sub_self]
    rw [srcEnds_tensor_get_left (by rw [length_srcEnds]; simp [Expr.src, hm₂]), srcEnds_identity_get (by omega)]
  have k2 : (tgtEnds ws (Expr.tensor (.identity m') (.comp (.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c))
      (.tensor (.coupon tl a b) (.identity m₁)))))[n + 2]? = some ((m₁, 0), true) := by
    rw [tgtEnds_tensor_get_right (by rw [length_tgtEnds]; simp [Expr.tgt, hm']), length_tgtEnds]
    simp only [Expr.tgt, hm']
    rw [tgtEnds_comp]
    rw [tgtEnds_tensor_get_right (by rw [length_tgtEnds]; simp [Expr.tgt, hb]), length_tgtEnds]
    simp only [Expr.tgt, hb, show n + 2 - 1 - (n + 1) = 0 by omega]
    rw [tgtEnds_identity_get (by omega)]
  have k3 : (srcEnds ws (Expr.tensor (.coupon tl a b) (.identity m₁)))[n + 1]? = some ((m₁, 0), false) := by
    rw [srcEnds_tensor_get_right (by rw [length_srcEnds]; simp [Expr.src, ha]), length_srcEnds]
    simp only [Expr.src, ha, Nat.sub_self]
    rw [srcEnds_identity_get (by omega)]
  have k4 : (tgtEnds ws (Expr.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c)))[n + 1]? =
      some ((c, 0), false) := by
    rw [tgtEnds_tensor_get_right (by rw [length_tgtEnds]; simp [Expr.tgt, hx₁, he₁]), length_tgtEnds]
    simp only [Expr.tgt, hx₁, he₁, List.length_append, Nat.add_zero, show n + 1 - n = 1 by omega]
    rw [tgtEnds_cup_get_snd (by omega) (by omega), hc]
  have k5 : (tgtEnds ws (Expr.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c)))[n]? = some ((c, 0), true) := by
    rw [tgtEnds_tensor_get_right (by rw [length_tgtEnds]; simp [Expr.tgt, hx₁, he₁]), length_tgtEnds]
    simp only [Expr.tgt, hx₁, he₁, List.length_append, Nat.add_zero, Nat.sub_self]
    rw [tgtEnds_cup_get_fst (by omega)]
  have k6 : (srcEnds ws (Expr.tensor (.coupon tl a b) (.identity m₁)))[n]? = some ((a, n), false) := by
    rw [srcEnds_tensor_get_left (by rw [length_srcEnds]; simp [Expr.src, ha]), srcEnds_coupon_get (by omega)]
  have m1 := endLinked_comp_mid' (listOne := listOne) (tsrc := tsrc) hnd k2 k1
  have m2 : EndLinked ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((c, 0), false) ((m₁, 0), false) :=
    ((endLinked_comp_mid' (listOne := listOne) (tsrc := tsrc) hf k4 k3).tensor_right hA).comp_left
  have m3 : EndLinked ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((c, 0), true) ((a, n), false) :=
    ((endLinked_comp_mid' (listOne := listOne) (tsrc := tsrc) hf k5 k6).tensor_right hA).comp_left
  exact (((((endLinked_flip ((m₂, 0), true)).trans' m1.symm').trans' (endLinked_flip ((m₁, 0), true))).trans'
    m2.symm').trans' (endLinked_flip ((c, 0), false))).trans' (m3.trans' (endLinked_flip ((a, n), false)))

/-- The target ends of the transition spelling, in closed form. -/
theorem mem_tgtEnds_tauSpell {e : (ℕ × ℕ) × Bool} :
    e ∈ tgtEnds ws (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ↔
      (e.1.1 = x₂ ∧ e.1.2 < (ws.word x₂).length ∧ e.2 = true) ∨
        (e.1.1 = m₂ ∧ e.1.2 < (ws.word m₂).length ∧ e.2 = true) ∨
          (e.1.1 = e₂ ∧ e.1.2 < (ws.word e₂).length ∧ e.2 = true) := by
  show e ∈ tgtEnds ws (Expr.tensor (.cap c') (.tensor (.identity x₂) (.tensor (.identity m₂) (.identity e₂)))) ↔ _
  simp only [tgtEnds_tensor, tgtEnds_cap, List.nil_append, List.mem_append, mem_tgtEnds_identity]

/-- The source ends of the transition spelling, in closed form. -/
theorem mem_srcEnds_tauSpell {e : (ℕ × ℕ) × Bool} :
    e ∈ srcEnds ws (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ↔
      (e.1.1 = m' ∧ e.1.2 < (ws.word m').length ∧ e.2 = false) ∨
        (e.1.1 = x₁ ∧ e.1.2 < (ws.word x₁).length ∧ e.2 = false) ∨
          (e.1.1 = e₁ ∧ e.1.2 < (ws.word e₁).length ∧ e.2 = false) := by
  have hcup : srcEnds ws (Expr.cup c) = [] := rfl
  show e ∈ srcEnds ws (Expr.tensor (.identity m') (.tensor (.tensor (.identity x₁) (.identity e₁)) (.cup c))) ↔ _
  simp only [srcEnds_tensor, hcup, List.append_nil, List.mem_append, mem_srcEnds_identity]

/-- The transport coupon is a triple of the transition spelling. -/
theorem mem_triples_tauSpell : (tl, a, b) ∈ recipeTriples (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) := by
  simp [tauSpell, recipeTriples]

/-- The tables of the transition spelling are of list one. -/
theorem tables_tauSpell (hl : listOne tl = true) :
    ∀ q ∈ recipeTriples (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl), listOne q.1 = true := by
  intro q hq
  simp only [tauSpell, recipeTriples, List.nil_append, List.append_nil, List.mem_singleton] at hq
  rw [hq]
  exact hl

include ha in
/-- The transport coupon gives a transport argument of the transition spelling. -/
theorem transportArg_tauSpell :
    TransportArg ws tl (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((a, n), true) :=
  ⟨(tl, a, b), mem_triples_tauSpell, rfl, rfl, by simp [ha], rfl⟩

include hnd hm' hx₁ he₁ hc ha hb hm₁ hc' hx₂ hm₂ he₂ in
/-- **The bent transport is fed** (Lemma 14.34): the travelling word reaches the source and the old current
the current argument. -/
theorem fed_tauSpell (hl : listOne tl = true) (htr : ∀ n k j, tsrc tl n k j = if j = 0 then none else some (j - 1))
    (hT : (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl).TablesOnce ws listOne tsrc)
    (hC : TablesContinue ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl)) :
    Fed ws listOne tsrc rail tl (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) := by
  refine fed_of_other hnd hT hC fun e he _ => ?_
  rcases he with he | he
  · exact absurd he (not_occIn_of_tables (tables_tauSpell hl) e)
  obtain ⟨⟨y, i⟩, β⟩ := e
  rcases mem_tgtEnds_tauSpell.mp he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨-, h2, -⟩
  · simp only at h1 h2 h3
    subst y β
    have hi : i < n := by omega
    have hmem : ((x₁, i), false) ∈ srcEnds ws (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) :=
      mem_srcEnds_tauSpell.mpr (Or.inr (Or.inl ⟨rfl, by simp only; omega, rfl⟩))
    exact ⟨((x₁, i), false), joinPartner_boundary ws listOne tsrc _ hnd _ (Or.inl hmem),
      (tauSpell_word hnd hm' hx₁ he₁ ha hb hc' hx₂ hl htr hi).symm', by simp, Or.inr hmem⟩
  · simp only at h1 h2 h3
    subst y β
    obtain rfl : i = 0 := by omega
    have hA : AnchorEnd ws listOne tl (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((a, n), true) :=
      Or.inr (Or.inr (transportArg_tauSpell ha))
    refine ⟨((a, n), true), joinPartner_transport_arg hnd hl htr mem_triples_tauSpell rfl (by simp [ha, hb])
      rfl (by simp [ha]) rfl, tauSpell_arg hnd hm' hx₁ he₁ hc ha hb hm₁ hc' hx₂ hm₂, fun h => ?_, Or.inl hA⟩
    exact (anchorEnd_not_boundary hnd hA).2 (h ▸ he)
  · simp only at h2
    omega

include hnd hm' hx₁ he₁ ha hb hc' hx₂ in
/-- **The strands of the bent transport from its source reach a start or its target** (Lemma 14.34): the new current
reaches the new current inside the transport, the travelling word the target. -/
theorem srcOK_tauSpell (hl : listOne tl = true) (htr : ∀ n k j, tsrc tl n k j = if j = 0 then none else some (j - 1))
    (hT : (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl).TablesOnce ws listOne tsrc)
    (hC : TablesContinue ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl)) :
    SrcOK ws listOne tsrc rail tl (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) := by
  refine srcOK_of_other hnd hT hC (not_occIn_of_tables (tables_tauSpell hl)) fun s hs _ => ?_
  obtain ⟨⟨y, i⟩, β⟩ := s
  rcases mem_srcEnds_tauSpell.mp hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨-, h2, -⟩
  · simp only at h1 h2 h3
    subst y β
    obtain rfl : i = 0 := by omega
    have hO : TransportOut ws tl (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((b, 0), false) :=
      ⟨(tl, a, b), mem_triples_tauSpell, rfl, rfl, rfl, by simp [hb], rfl⟩
    have hfree : joinPartner ws listOne tsrc (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) ((b, 0), false) = none := by
      rw [joinPartner_insideEnd ws listOne tsrc _ hnd _ mem_triples_tauSpell _ (Or.inl ⟨rfl, rfl⟩)]
      simp [joinPartner, hl, htr, hb]
    refine ⟨((b, 0), false), hfree, tauSpell_src_out hnd hm' hb hc', fun h => ?_, Or.inl (Or.inr (Or.inl hO))⟩
    exact (anchorEnd_not_boundary (listOne := listOne) hnd (Or.inr (Or.inl hO))).1 (h ▸ hs)
  · simp only at h1 h2 h3
    subst y β
    have hi : i < n := by omega
    have hmem : ((x₂, i), true) ∈ tgtEnds ws (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) :=
      mem_tgtEnds_tauSpell.mpr (Or.inl ⟨rfl, by simp only; omega, rfl⟩)
    exact ⟨((x₂, i), true), joinPartner_boundary ws listOne tsrc _ hnd _ (Or.inr hmem),
      tauSpell_word hnd hm' hx₁ he₁ ha hb hc' hx₂ hl htr hi, by simp, Or.inr (Or.inr hmem)⟩
  · simp only at h2
    omega

include hnd hm' hx₁ he₁ hc ha hb hm₁ hc' hx₂ hm₂ he₂ in
/-- **The place of the old current reaches the current argument** (Lemma 14.34). -/
theorem argTargets_tauSpell (hl : listOne tl = true)
    (htr : ∀ n k j, tsrc tl n k j = if j = 0 then none else some (j - 1)) :
    ArgTargets ws listOne tsrc tl (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) n := by
  intro k t hk ht
  have hlen : (tgtEnds ws (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl)).length = n + 1 := by
    rw [length_tgtEnds]
    simp [tauSpell, Expr.tgt, hx₂, hm₂, he₂]
  obtain rfl : k = n := by
    have := (List.getElem?_eq_some_iff.mp ht).1
    omega
  have hn : (tgtEnds ws (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl))[k]? = some ((m₂, 0), true) := by
    show (tgtEnds ws (Expr.tensor (.cap c') (.tensor (.identity x₂) (.tensor (.identity m₂) (.identity e₂)))))[k]? = _
    rw [tgtEnds_tensor, tgtEnds_cap, List.nil_append,
      tgtEnds_tensor_get_right (by rw [length_tgtEnds]; simp [Expr.tgt, hx₂]), length_tgtEnds]
    simp only [Expr.tgt, hx₂, Nat.sub_self]
    rw [tgtEnds_tensor_get_left (by rw [length_tgtEnds]; simp [Expr.tgt, hm₂]), tgtEnds_identity_get (by omega)]
  rw [hn, Option.some.injEq] at ht
  subst ht
  exact ⟨((a, k), true), transportArg_tauSpell ha,
    joinPartner_transport_arg hnd hl htr mem_triples_tauSpell rfl (by simp [ha, hb]) rfl (by simp [ha]) rfl,
    tauSpell_arg hnd hm' hx₁ he₁ hc ha hb hm₁ hc' hx₂ hm₂⟩

end Tau

/-! ## The spellings of the bent transport -/

/-- A spelling of the transition spelling is a transition spelling. -/
theorem wordsRel_tauSpell {m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ : ℕ} {ws' : WordProgram} {r' : SymPlGH.Record.Direct.Expr}
    (h : WordsRel ws ws' (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) r') :
    ∃ M' X₁ E₁ C A B M₁ C' X₂ M₂ E₂, r' = tauSpell M' X₁ E₁ C A B M₁ C' X₂ M₂ E₂ tl ∧
      ws'.word M' = ws.word m' ∧ ws'.word X₁ = ws.word x₁ ∧ ws'.word E₁ = ws.word e₁ ∧ ws'.word C = ws.word c ∧
      ws'.word A = ws.word a ∧ ws'.word B = ws.word b ∧ ws'.word M₁ = ws.word m₁ ∧ ws'.word C' = ws.word c' ∧
      ws'.word X₂ = ws.word x₂ ∧ ws'.word M₂ = ws.word m₂ ∧ ws'.word E₂ = ws.word e₂ := by
  unfold tauSpell at h
  obtain ⟨F₁, G₁, rfl, hF, hG⟩ := wordsRel_comp h
  obtain ⟨F₂, F₃, rfl, hF₂, hF₃⟩ := wordsRel_tensor hF
  obtain ⟨M', rfl, h1⟩ := wordsRel_identity hF₂
  obtain ⟨L₁, L₂, rfl, hL₁, hL₂⟩ := wordsRel_comp hF₃
  obtain ⟨L₃, L₄, rfl, hL₃, hL₄⟩ := wordsRel_tensor hL₁
  obtain ⟨I₁, I₂, rfl, hI₁, hI₂⟩ := wordsRel_tensor hL₃
  obtain ⟨X₁, rfl, h2⟩ := wordsRel_identity hI₁
  obtain ⟨E₁, rfl, h3⟩ := wordsRel_identity hI₂
  obtain ⟨C, rfl, h4⟩ := wordsRel_cup hL₄
  obtain ⟨K₁, K₂, rfl, hK₁, hK₂⟩ := wordsRel_tensor hL₂
  obtain ⟨A, B, rfl, h5, h6⟩ := wordsRel_coupon hK₁
  obtain ⟨M₁, rfl, h7⟩ := wordsRel_identity hK₂
  obtain ⟨G₂, G₃, rfl, hG₂, hG₃⟩ := wordsRel_tensor hG
  obtain ⟨C', rfl, h8⟩ := wordsRel_cap hG₂
  obtain ⟨J₁, J₂, rfl, hJ₁, hJ₂⟩ := wordsRel_tensor hG₃
  obtain ⟨X₂, rfl, h9⟩ := wordsRel_identity hJ₁
  obtain ⟨J₃, J₄, rfl, hJ₃, hJ₄⟩ := wordsRel_tensor hJ₂
  obtain ⟨M₂, rfl, h10⟩ := wordsRel_identity hJ₃
  obtain ⟨E₂, rfl, h11⟩ := wordsRel_identity hJ₄
  exact ⟨M', X₁, E₁, C, A, B, M₁, C', X₂, M₂, E₂, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

section TauRecipe

variable {m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ n : ℕ}
  (hm' : (ws.word m').length = 1) (hx₁ : (ws.word x₁).length = n) (he₁ : (ws.word e₁).length = 0)
  (hc : (ws.word c).length = 1) (ha : (ws.word a).length = n + 1) (hb : (ws.word b).length = n + 1)
  (hm₁ : (ws.word m₁).length = 1) (hc' : (ws.word c').length = 1) (hx₂ : (ws.word x₂).length = n)
  (hm₂ : (ws.word m₂).length = 1) (he₂ : (ws.word e₂).length = 0)
  (hl : listOne tl = true) (htr : ∀ n k j, tsrc tl n k j = if j = 0 then none else some (j - 1))

include hm' hx₁ he₁ hc ha hb hm₁ hc' hx₂ hm₂ he₂ hl htr in
/-- **Every spelling of the bent transport is fed.** -/
theorem fedRecipe_tauSpell : FedRecipe ws listOne tsrc rail tl (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) := by
  intro ws' r' hr hnd hT _ hC
  obtain ⟨M', X₁, E₁, C, A, B, M₁, C', X₂, M₂, E₂, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    wordsRel_tauSpell hr
  exact fed_tauSpell (n := n) hnd (by rw [h1]; exact hm') (by rw [h2]; exact hx₁) (by rw [h3]; exact he₁)
    (by rw [h4]; exact hc) (by rw [h5]; exact ha) (by rw [h6]; exact hb) (by rw [h7]; exact hm₁)
    (by rw [h8]; exact hc') (by rw [h9]; exact hx₂) (by rw [h10]; exact hm₂) (by rw [h11]; exact he₂) hl htr hT hC

include hm' hx₁ he₁ ha hb hc' hx₂ hl htr in
/-- **In every spelling of the bent transport the strands from the source reach a start or the target.** -/
theorem srcOKRecipe_tauSpell : SrcOKRecipe ws listOne tsrc rail tl (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) := by
  intro ws' r' hr hnd hT _ hC
  obtain ⟨M', X₁, E₁, C, A, B, M₁, C', X₂, M₂, E₂, rfl, h1, h2, h3, -, h5, h6, -, h8, h9, -, -⟩ :=
    wordsRel_tauSpell hr
  exact srcOK_tauSpell (n := n) hnd (by rw [h1]; exact hm') (by rw [h2]; exact hx₁) (by rw [h3]; exact he₁)
    (by rw [h5]; exact ha) (by rw [h6]; exact hb) (by rw [h8]; exact hc') (by rw [h9]; exact hx₂) hl htr hT hC

include hm' hx₁ he₁ hc ha hb hm₁ hc' hx₂ hm₂ he₂ hl htr in
/-- **In every spelling of the bent transport the place of the old current reaches the current argument.** -/
theorem argTargetsRecipe_tauSpell :
    ArgTargetsRecipe ws listOne tsrc tl (tauSpell m' x₁ e₁ c a b m₁ c' x₂ m₂ e₂ tl) n := by
  intro ws' r' hr hnd _ _ _
  obtain ⟨M', X₁, E₁, C, A, B, M₁, C', X₂, M₂, E₂, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    wordsRel_tauSpell hr
  exact argTargets_tauSpell (n := n) hnd (by rw [h1]; exact hm') (by rw [h2]; exact hx₁) (by rw [h3]; exact he₁)
    (by rw [h4]; exact hc) (by rw [h5]; exact ha) (by rw [h6]; exact hb) (by rw [h7]; exact hm₁)
    (by rw [h8]; exact hc') (by rw [h9]; exact hx₂) (by rw [h10]; exact hm₂) (by rw [h11]; exact he₂) hl htr

end TauRecipe

/-- **No place of the target of an identity lies at or beyond the length of its word.** -/
theorem argTargetsRecipe_identity (w : ℕ) :
    ArgTargetsRecipe ws listOne tsrc tl (.identity w) (ws.word w).length := by
  intro ws' r' hr _ _ _ _ k t hk ht
  obtain ⟨w', rfl, hw⟩ := wordsRel_identity hr
  have := (List.getElem?_eq_some_iff.mp ht).1
  rw [length_tgtEnds] at this
  simp only [Expr.tgt, hw] at this
  omega

end Expr


end SymPlGH.Record.Direct
