module

public import SymPlGH.Paper.Section14RecordKitFormOps

/-!
# The rotation of a node with a sound form, with the maps of the kit (proof of Lemma 14.23, `Boxes`)

The rotation rule for base-vector forms (`formSound_rotate`) takes a map `G` of the system that carries the base
vectors of the new form across the string `P^∨` of the rotated letters. With the operations of the kit
(`KitFormOps`), `G` is the map `rotG` of the two transports of the present sides (the identity for an absent side),
read across the string of a node `p` of the program with `word p = P^∨`. The rotation of the node of a form `f` by
its first `|P|` letters writes five nodes (`rotateNodes`): the two transports, the snake `rotMap`, the fixed scalar of
the rotation times the snake (the new map) and the rotation of the node; the rotated node has the sound form
`rotateForm` (`formSound_rotateNodes`), its value is the rotated value, and its map is generated when the map of `f`
is.

Proof of Lemma 14.23, `Boxes`, rotation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The node carrying the base vector of one side** of a form across the string of the node `p`: the transport of
the kit for a present wire, the identity on the string for an absent one. -/
def rotSideNode (ops : KitFormOps K Kt letters bank Gen) (s : Bool) (Q : Word) (p : ℕ) : Option ℕ → ENode
  | some b => .transport p (ops.rotWire s Q b) ops.rotInv
  | none => .ident p

/-- The letters of an optional wire in the kit (none for an absent one). -/
def optWire (K : RecordKit) (o : Option ℕ) : Word := o.toList.map K.wire

/-- The base vector of an optional wire (the unit for an absent one). -/
def optBase (K : RecordKit) (o : Option ℕ) : NVal := (o.map K.base).getD NVal.unit

/-- **The nodes of the rotation** of the node of the form `f` by its first `k` letters, across the string of the node
`p` of the program: the transports of the two sides, the snake, the scalar of the rotation times the snake, and the
rotation of the node. -/
def rotateNodes (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k : ℕ) : List ENode :=
  [rotSideNode ops true (r.program.word p) p f.right, rotSideNode ops false (r.program.word p) p f.left,
    .rotMap r.exprs.length (r.exprs.length + 1) f.map k,
    .scalar (ops.rotConst f.right f.left (r.program.word p)) (r.exprs.length + 2), .rotate f.node k]

/-- **The form of the rotated node**: the wires carried across the string of `p`, the new map and the new node. -/
def rotateForm (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p : ℕ) : BVForm :=
  ⟨r.exprs.length + 4, f.right.map (ops.rotWire true (r.program.word p)),
    f.left.map (ops.rotWire false (r.program.word p)), r.exprs.length + 3⟩

theorem optBase_baseOf (K : RecordKit) (R L : Option ℕ) : K.baseOf R L = (optBase K R).tensor (optBase K L) := rfl

/-- The base vector of an optional bank wire: on the empty input, on the letters of the wire. -/
theorem optBase_shape (ops : KitFormOps K Kt letters bank Gen) {s : Bool} {o : Option ℕ} (ho : OptBank bank s o) :
    (optBase K o).src = [] ∧ (optBase K o).tgt = optWire K o := by
  cases o with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
    have hb : bank s b := ho b rfl
    exact ⟨ops.base_src s b hb, ops.base_tgt s b hb⟩

/-- The identity on a word next to the unit. -/
theorem sendsM_ident_unit (dim : ℕ → ℕ) (Q : Word) :
    SendsM dim (identVal Q) (NVal.unit.tensor (identVal Q)) (NVal.smul 1 ((identVal Q).tensor NVal.unit)) := by
  intro o i vo vi
  have h := SendsM.ident dim Q (NVal.unit.tensor (identVal Q)) o i vo vi
  rw [h]
  have lo : o.length = Q.length := valid_length vo
  have li : i.length = Q.length := by
    have := valid_length vi
    simpa [NVal.tensor, NVal.unit, identVal] using this
  simp only [List.take_of_length_le (le_of_eq li), List.drop_of_length_le (le_of_eq li), NVal.tensor, NVal.smul, NVal.unit, identVal, List.length_nil, List.take_zero, List.drop_zero,
    List.take_of_length_le (le_of_eq lo), List.drop_of_length_le (le_of_eq lo)]
  simp

/-- **One side of a rotation**: the value of its node goes from the carried wire and the string to the string and
the wire, sends the carried base vector to the constant of the side times the base vector, is natural and
generated. -/
theorem rotSide_spec (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) (s : Bool)
    {Q : Word} (hQ : MagicBlocks.OnWord letters Q) {ws : WordProgram} {p : ℕ} (hp : ws.word p = Q)
    (env : ℕ → NVal) {o : Option ℕ} (ho : OptBank bank s o) :
    ((rotSideNode ops s Q p o).value K ws env).src = optWire K (o.map (ops.rotWire s Q)) ++ Q ∧
      ((rotSideNode ops s Q p o).value K ws env).tgt = Q ++ optWire K o ∧
      SendsM K.A.dim ((rotSideNode ops s Q p o).value K ws env)
        ((optBase K (o.map (ops.rotWire s Q))).tensor (identVal Q))
        (NVal.smul (o.elim 1 (ops.rotC s Q)) ((identVal Q).tensor (optBase K o))) ∧
      NaturalVal Kt ((rotSideNode ops s Q p o).value K ws env) ∧ Gen ((rotSideNode ops s Q p o).value K ws env) := by
  cases o with
  | none =>
    have e : (rotSideNode ops s Q p none).value K ws env = identVal Q := by
      show ENode.value K ws env (.ident p) = _
      rw [ENode.value_ident, hp]
    rw [e]
    exact ⟨by simp [identVal, optWire], by simp [identVal, optWire], sendsM_ident_unit K.A.dim Q,
      natural_ident Q, M.ident Q hQ⟩
  | some b =>
    have hb : bank s b := ho b rfl
    have e : (rotSideNode ops s Q p (some b)).value K ws env = K.transport Q (ops.rotWire s Q b) ops.rotInv := by
      show ENode.value K ws env (.transport p (ops.rotWire s Q b) ops.rotInv) = _
      simp only [ENode.value, hp]
    rw [e]
    exact ⟨by rw [ops.rot_src s Q b hb hQ]; rfl, by rw [ops.rot_tgt s Q b hb hQ]; rfl, ops.rot_sends s Q b hb hQ,
      ops.rot_natural s Q b hb hQ, ops.rot_gen s Q b hb hQ⟩

/-- The wires carried across a string stay in the bank. -/
theorem optBank_rotWire (ops : KitFormOps K Kt letters bank Gen) {s : Bool} {Q : Word}
    (hQ : MagicBlocks.OnWord letters Q) {o : Option ℕ} (ho : OptBank bank s o) :
    OptBank bank s (o.map (ops.rotWire s Q)) := by
  intro b hb
  cases o with
  | none => simp at hb
  | some b₀ =>
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact ops.rotWire_bank s Q b₀ (ho b₀ rfl) hQ

/-- The letters of an optional bank wire are listed when the bank wires are. -/
theorem onWord_optWire {s : Bool} {o : Option ℕ} (ho : OptBank bank s o)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) : MagicBlocks.OnWord letters (optWire K o) := by
  intro x hx
  cases o with
  | none => simp [optWire] at hx
  | some b =>
    simp only [optWire, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hx
    subst hx
    exact hbl s b (ho b rfl)

/-- **The rotation of a node with a sound form** (proof of Lemma 14.23, `Boxes`, rotation): for a sound form `f`
with bank wires whose node and map have the string `P R`, and a node `p` of the program with the string `P^∨` of
listed letters, the five nodes `rotateNodes` give the node `|r.exprs| + 4` with the sound form `rotateForm`, whose
value is the node rotated by `|P|` letters; the map of the new form is generated when the map of `f` is and the
letters of the bank wires are listed. -/
theorem formSound_rotateNodes (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {r : Record} {f : BVForm}
    (hf : r.FormSoundAt K Kt f) (hR : OptBank bank true f.right) (hL : OptBank bank false f.left) {p : ℕ}
    {P R : Word} (hp : r.program.word p = WordNode.dualWord P)
    (hQ : MagicBlocks.OnWord letters (r.program.word p)) (hv : (nodeValue K r f.node).tgt = P ++ R)
    (hJ : (nodeValue K r f.map).tgt = P ++ R) :
    (r.pushExprs (rotateNodes ops r f p P.length)).FormSoundAt K Kt (rotateForm ops r f p) ∧
      nodeValue K (r.pushExprs (rotateNodes ops r f p P.length)) (r.exprs.length + 4) =
        NVal.rotateOut P.length (nodeValue K r f.node) ∧
      ((∀ s b, bank s b → (K.wire b).1 ∈ letters) → Gen (nodeValue K r f.map) →
        Gen (nodeValue K (r.pushExprs (rotateNodes ops r f p P.length)) (r.exprs.length + 3))) := by
  obtain ⟨hn, hm, hb, h⟩ := hf
  set Q := r.program.word p with hQdef
  set n := r.exprs.length with hn'
  set eR := rotSideNode ops true Q p f.right
  set eL := rotSideNode ops false Q p f.left
  set eM : ENode := .rotMap n (n + 1) f.map P.length
  set ci := ops.rotConst f.right f.left Q
  set r₃ := r.pushExprs [eR, eL, eM] with hr₃
  have hlen₃ : r₃.exprs.length = n + 3 := by rw [hr₃, Record.pushExprs_length]; rfl
  have hsplit : rotateNodes ops r f p P.length = [eR, eL, eM] ++ rotNodes f (n + 2) ci P.length := rfl
  have hQP : WordNode.dualWord Q = P := by rw [hp, dualWord_dualWord]
  have hlQ : Q.length = P.length := by rw [hp, length_dualWord']
  have hP : MagicBlocks.OnWord letters P := hQP ▸ MapClosure.onWord_dual hQ
  -- the values of the three first nodes
  set TR := eR.value K r.program (nodeValue K r)
  set TL := eL.value K r.program (nodeValue K (r.pushExprs [eR]))
  obtain ⟨sR, tR, sendR, natR, genR⟩ := rotSide_spec ops M true hQ rfl (nodeValue K r) hR
  obtain ⟨sL, tL, sendL, nat_l, genL⟩ := rotSide_spec ops M false hQ rfl (nodeValue K (r.pushExprs [eR])) hL
  set AR' := optWire K (f.right.map (ops.rotWire true Q))
  set AL' := optWire K (f.left.map (ops.rotWire false Q))
  set AR := optWire K f.right
  set AL := optWire K f.left
  set G := rotG K.A.dim TR TL AR' AL with hGdef
  have hJ₂ : (nodeValue K (r.pushExprs [eR, eL]) f.map).tgt = P ++ R := by
    rw [nodeValue_pushExprs_lt K r _ hm]; exact hJ
  have hTR : nodeValue K (r.pushExprs [eR, eL]) n = TR := by
    have e := nodeValue_pushExprs_mid K r [] eR [eL]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at e
    exact e
  have hTL : nodeValue K (r.pushExprs [eR, eL]) (n + 1) = TL := by
    have e := nodeValue_pushExprs_mid K r [eR] eL []
    simp only [List.singleton_append, List.length_singleton] at e
    exact e
  have vM : nodeValue K r₃ (n + 2) = snakeVal K.A.dim (AR' ++ AL') Q R G (nodeValue K r f.map) := by
    have e := nodeValue_pushExprs_mid K r [eR, eL] eM []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e
    rw [show n + 2 = r.exprs.length + (0 + 1 + 1) by omega, e]
    rw [value_rotMap K r.program (nodeValue K (r.pushExprs [eR, eL])) (Q := Q) (AR' := AR') (AL' := AL')
      (AR := AR) (AL := AL) (P := P) (R := R) (by rw [hTR]; exact sR) (by rw [hTR]; exact tR)
      (by rw [hTL]; exact sL) (by rw [hTL]; exact tL) hJ₂ hlQ rfl, hTR, hTL,
      nodeValue_pushExprs_lt K r _ hm]
  -- the shapes of the base vectors
  obtain ⟨bRs, bRt⟩ := optBase_shape ops hR
  obtain ⟨bLs, bLt⟩ := optBase_shape ops hL
  obtain ⟨bRs', bRt'⟩ := optBase_shape ops (optBank_rotWire ops hQ hR)
  obtain ⟨bLs', bLt'⟩ := optBase_shape ops (optBank_rotWire ops hQ hL)
  have hbs : (K.baseOf f.right f.left).src = [] := by
    show (optBase K f.right).src ++ (optBase K f.left).src = []
    rw [bRs, bLs]; rfl
  have hb's : (K.baseOf (f.right.map (ops.rotWire true Q)) (f.left.map (ops.rotWire false Q))).src = [] := by
    show (optBase K _).src ++ (optBase K _).src = []
    rw [bRs', bLs']; rfl
  have hb't : (K.baseOf (f.right.map (ops.rotWire true Q)) (f.left.map (ops.rotWire false Q))).tgt = AR' ++ AL' := by
    show (optBase K _).tgt ++ (optBase K _).tgt = _
    rw [bRt', bLt']
  have hmsrc : (nodeValue K r f.map).src = AR ++ AL := by
    rw [hb]; show (optBase K f.right).tgt ++ (optBase K f.left).tgt = _; rw [bRt, bLt]
  -- the carrying map
  have hGs : G.src = (AR' ++ AL') ++ WordNode.dualWord P := by
    show AR' ++ TL.src = _
    rw [sL, ← hQP, dualWord_dualWord, List.append_assoc]
  have hGt : G.tgt = WordNode.dualWord P ++ (nodeValue K r f.map).src := by
    show TR.tgt ++ AL = _
    rw [tR, hmsrc, ← hQP, dualWord_dualWord, List.append_assoc]
  have carry := rotG_sends (dim := K.A.dim) (TR := TR) (TL := TL)
    (bR' := optBase K (f.right.map (ops.rotWire true Q))) (bL' := optBase K (f.left.map (ops.rotWire false Q)))
    (bR := optBase K f.right) (bL := optBase K f.left) (Q := Q) (AR' := AR') (AL' := AL') (AR := AR) (AL := AL)
    sR tR sL tL bRt' bRs' bLs' bRt bRs bLt bLs sendR sendL
  have hc : f.right.elim 1 (ops.rotC true Q) * f.left.elim 1 (ops.rotC false Q) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · cases hr : f.right with
      | none => simp
      | some b => exact ops.rotC_ne true Q b (hR b (by simp [hr])) hQ
    · cases hl : f.left with
      | none => simp
      | some b => exact ops.rotC_ne false Q b (hL b (by simp [hl])) hQ
  have hci : K.const ci = (f.right.elim 1 (ops.rotC true Q) * f.left.elim 1 (ops.rotC false Q))⁻¹ :=
    ops.rot_const f.right f.left Q hR hL hQ
  have natG : NaturalVal Kt G := by
    rw [hGdef]; unfold rotG; rw [hdim]
    exact natural_comp (by show AR' ++ TL.tgt = TR.src ++ AL; rw [tL, sR, List.append_assoc])
      (natural_tensor (natural_ident AR') nat_l) (natural_tensor natR (natural_ident AL))
  -- the rule
  have hmap₃ : nodeValue K r₃ f.map = nodeValue K r f.map := nodeValue_pushExprs_lt K r _ hm
  have hf₃ : r₃.FormSoundAt K Kt f := Record.FormSoundAt.pushExprs ⟨hn, hm, hb, h⟩ _
  have hv₃ : (nodeValue K r₃ f.node).tgt = P ++ R := by rw [nodeValue_pushExprs_lt K r _ hn]; exact hv
  have hJ₃ : (nodeValue K r₃ f.map).tgt = P ++ R := by rw [hmap₃]; exact hJ
  have hQd : Q = WordNode.dualWord P := hp
  have carry' : SendsM K.A.dim G ((K.baseOf (f.right.map (ops.rotWire true Q)) (f.left.map (ops.rotWire false Q))).tensor
      (identVal (WordNode.dualWord P)))
      (NVal.smul (f.right.elim 1 (ops.rotC true Q) * f.left.elim 1 (ops.rotC false Q))
        ((identVal (WordNode.dualWord P)).tensor (K.baseOf f.right f.left))) := by
    rw [optBase_baseOf, optBase_baseOf, ← hQd]; exact carry
  have key := formSound_rotate (sm := n + 2) (ci := ci) (G := G) (U' := AR' ++ AL')
    (R' := f.right.map (ops.rotWire true Q)) (L' := f.left.map (ops.rotWire false Q)) hdim PL hf₃ hc hci hP hv₃ hJ₃
    hbs hGs (by rw [hGt, hmap₃]) hb't hb's carry' natG
    (by rw [vM]; rfl) (by rw [vM]; show R ++ WordNode.dualWord Q = _; rw [hQd])
    (fun o i _ _ => by rw [vM, hmap₃, hQd])
  rw [hlen₃] at key
  rw [hsplit, Record.pushExprs_append]
  refine ⟨key, ?_, fun hbl gJ => ?_⟩
  · have e := nodeValue_pushExprs_mid K r₃ [.scalar ci (n + 2)] (.rotate f.node P.length) []
    simp only [List.singleton_append, List.length_singleton] at e
    rw [show n + 4 = r₃.exprs.length + 1 by rw [hlen₃]]
    rw [show rotNodes f (n + 2) ci P.length = [ENode.scalar ci (n + 2), .rotate f.node P.length] from rfl, e]
    show NVal.rotateOut P.length (nodeValue K (r₃.pushExprs [.scalar ci (n + 2)]) f.node) = _
    rw [nodeValue_pushExprs_lt K r₃ _ (by rw [hlen₃]; omega), nodeValue_pushExprs_lt K r _ hn]
  · have e := nodeValue_pushExprs_mid K r₃ [] (.scalar ci (n + 2)) [.rotate f.node P.length]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at e
    rw [show n + 3 = r₃.exprs.length by rw [hlen₃]]
    rw [show rotNodes f (n + 2) ci P.length = [ENode.scalar ci (n + 2), .rotate f.node P.length] from rfl, e]
    show Gen (NVal.smul (K.const ci) (nodeValue K r₃ (n + 2)))
    rw [vM]
    have hAR' := onWord_optWire (optBank_rotWire ops hQ hR) hbl
    have hAL' := onWord_optWire (optBank_rotWire ops hQ hL) hbl
    have hAL := onWord_optWire hL hbl
    refine M.smul _ (M.snake (P := P) hQP hQ ?_ (by show AR' ++ TL.src = _; rw [sL, List.append_assoc]) ?_ hJ (M.rotG (AR := AR) hAR' hAL sR tL genR genL) gJ)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hAR' x hx
      · exact hAL' x hx
    · show TR.tgt ++ AL = _; rw [tR, hmsrc, List.append_assoc]

end SymPlGH.Paper.Section14Record
