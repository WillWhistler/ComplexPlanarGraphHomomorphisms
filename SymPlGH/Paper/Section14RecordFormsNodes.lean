module

public import SymPlGH.Paper.Section14RecordFormsMaps
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The base-vector forms of a record under the operations on boxes

The proof of Lemma 14.23 (paragraph `Boxes`) stores with every node of an expression its base-vector form: the node,
the displacement wires of the two sides and a node of its map of the system (`BVForm`). A form is sound
(`Record.FormSoundAt`) when the node is the map applied to the base vectors of the kit, at every valid index list,
and the map commutes with the passages of both colours; `Record.FormsSound` asks this of every stored form
(`formsSound_iff`).

The nodes of an operation on boxes are appended to the expressions one at a time (`Record.pushExpr`); the values of
the earlier nodes do not change (`nodeValue_pushExpr_lt`, `FormSoundAt.pushExpr`), and the new node has the value of
its operation on them (`nodeValue_pushExpr_last`). For each operation the nodes of its map are written before it:

* **closing** a node at a letter against the string of a node `p` of the program: the map is closed the same way
  (`formSound_close`);
* **placing a cup** of the string of `p` at a letter: the map places the same cup (`formSound_placeCup`);
* **juxtaposition** of two nodes: the tensor product of their maps, composed with a gathering map `G` of the kit
  (`(1 ⊗ π⁻¹ ⊗ 1)(R* ⊗ R*)`, `juxtG_sends`), times the fixed scalar `c⁻¹` of the kit (`formSound_juxt`);
* **rotation** of a node by the string `P` of its first letters: the snake of `P` with the carrying map
  `(π_R ⊗ 1)(1 ⊗ π_L)` of the two transports (`ENode.rotMap`, `value_rotMap`, `rotG_sends`), times the fixed scalar
  `c⁻¹` (`formSound_rotate`).

The maps of the forms stay in every class of maps closed under the operations of the rules (`MapClosure`,
`MapClosure.juxt`, `MapClosure.rotG`, `MapClosure.snake`).

Proof of Lemma 14.23, `Boxes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

/-! ## Appending nodes to the expressions -/

/-- **A node appended to the expressions** of a record. -/
def Record.pushExpr (r : Record) (e : ENode) : Record := { r with exprs := r.exprs ++ [e] }

theorem valuesFrom_append' (K : RecordKit) (ws : WordProgram) : ∀ (acc : List NVal) (a b : List ENode),
    valuesFrom K ws acc (a ++ b) = valuesFrom K ws (valuesFrom K ws acc a) b
  | _, [], _ => rfl
  | acc, e :: a, b => valuesFrom_append' K ws _ a b

theorem length_valuesFrom (K : RecordKit) (ws : WordProgram) : ∀ (acc : List NVal) (es : List ENode),
    (valuesFrom K ws acc es).length = acc.length + es.length
  | acc, [] => by simp [valuesFrom]
  | acc, e :: rest => by
    rw [valuesFrom, length_valuesFrom]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem valuesFrom_snoc (K : RecordKit) (ws : WordProgram) (es : List ENode) (e : ENode) :
    valuesFrom K ws [] (es ++ [e]) =
      valuesFrom K ws [] es ++ [e.value K ws fun j => (valuesFrom K ws [] es).getD j NVal.unit] := by
  rw [valuesFrom_append']
  rfl

@[simp] theorem Record.pushExpr_program (r : Record) (e : ENode) : (r.pushExpr e).program = r.program := rfl

@[simp] theorem Record.pushExpr_exprs_length (r : Record) (e : ENode) :
    (r.pushExpr e).exprs.length = r.exprs.length + 1 := by
  simp [Record.pushExpr]

/-- **The earlier nodes keep their values.** -/
theorem nodeValue_pushExpr_lt (K : RecordKit) (r : Record) (e : ENode) {i : ℕ} (hi : i < r.exprs.length) :
    nodeValue K (r.pushExpr e) i = nodeValue K r i := by
  simp only [nodeValue, Record.pushExpr]
  rw [valuesFrom_snoc]
  have hl : i < (valuesFrom K r.program [] r.exprs).length := by
    rw [length_valuesFrom]; simpa using hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

/-- **The appended node has the value of its operation** on the values of the earlier nodes. -/
theorem nodeValue_pushExpr_last (K : RecordKit) (r : Record) (e : ENode) :
    nodeValue K (r.pushExpr e) r.exprs.length = e.value K r.program (nodeValue K r) := by
  simp only [nodeValue, Record.pushExpr]
  rw [valuesFrom_snoc]
  have hl : (valuesFrom K r.program [] r.exprs).length = r.exprs.length := by
    rw [length_valuesFrom]; simp
  rw [← hl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
  rfl

/-! ## Sound forms -/

/-- **A sound base-vector form** of a record: its node and map are nodes of the expressions, the map reads the
string of the base vectors of the form, and the node is the map applied to those base vectors (`FormOf`). -/
def Record.FormSoundAt (K : RecordKit) (Kt : OpenKit) (r : Record) (f : BVForm) : Prop :=
  f.node < r.exprs.length ∧ f.map < r.exprs.length ∧ (nodeValue K r f.map).src = (K.baseOf f.right f.left).tgt ∧
    FormOf K.A.dim Kt (nodeValue K r f.node) (K.baseOf f.right f.left) (nodeValue K r f.map)

theorem formsSound_iff (K : RecordKit) (Kt : OpenKit) (r : Record) :
    r.FormsSound K Kt ↔ (∀ f ∈ r.forms, r.FormSoundAt K Kt f) ∧ ∀ face ∈ r.faces, ∃ f ∈ r.forms, f.node = face.2.2 :=
  Iff.rfl

/-- **A sound form stays sound** when a node is appended. -/
theorem Record.FormSoundAt.pushExpr {K : RecordKit} {Kt : OpenKit} {r : Record} {f : BVForm}
    (h : r.FormSoundAt K Kt f) (e : ENode) : (r.pushExpr e).FormSoundAt K Kt f := by
  obtain ⟨hn, hm, hs, hf⟩ := h
  refine ⟨by simp; omega, by simp; omega, ?_⟩
  rw [nodeValue_pushExpr_lt K r e hn, nodeValue_pushExpr_lt K r e hm]
  exact ⟨hs, hf⟩

/-- The value of the identity node is the identity on the string of its node of the program. -/
theorem ENode.value_ident (K : RecordKit) (ws : WordProgram) (env : ℕ → NVal) (p : ℕ) :
    (ENode.ident p).value K ws env = identVal (ws.word p) := rfl

/-! ## Closing -/

/-- **The form of a closed node** (proof of Lemma 14.23, `Boxes`, closing): for a sound form `f` whose node has the
string `Y₁ Y Y^∨ Y₂`, `Y` the string of the node `p` of the program, the closing of the map (`close f.map |Y₁| p`) and
then of the node (`close f.node |Y₁| p`) are appended; the closed node has the sound form with the closed map and the
same base vectors. -/
theorem formSound_close {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) {r : Record} {f : BVForm} (hf : r.FormSoundAt K Kt f) {Y₁ Y₂ : Word} (p : ℕ)
    (hY : MagicBlocks.OnWord letters (r.program.word p))
    (hv : (nodeValue K r f.node).tgt = Y₁ ++ ((r.program.word p ++ WordNode.dualWord (r.program.word p)) ++ Y₂))
    (hJ : (nodeValue K r f.map).tgt = (nodeValue K r f.node).tgt) :
    ((r.pushExpr (.close f.map Y₁.length p)).pushExpr (.close f.node Y₁.length p)).FormSoundAt K Kt
      ⟨r.exprs.length + 1, f.right, f.left, r.exprs.length⟩ := by
  obtain ⟨hn, hm, hs, h⟩ := hf
  set r₁ := r.pushExpr (.close f.map Y₁.length p)
  refine ⟨by simp [r₁], by simp [r₁], ?_⟩
  have e₁ : nodeValue K (r₁.pushExpr (.close f.node Y₁.length p)) r.exprs.length =
      NVal.closeOut K.A.dim Y₁.length (r.program.word p).length (nodeValue K r f.map) := by
    rw [nodeValue_pushExpr_lt K r₁ _ (by simp [r₁]), nodeValue_pushExpr_last]
    rfl
  have e₂ : nodeValue K (r₁.pushExpr (.close f.node Y₁.length p)) (r.exprs.length + 1) =
      NVal.closeOut K.A.dim Y₁.length (r.program.word p).length (nodeValue K r f.node) := by
    have l : r.exprs.length + 1 = r₁.exprs.length := by simp [r₁]
    rw [l, nodeValue_pushExpr_last]
    show NVal.closeOut K.A.dim Y₁.length (r.program.word p).length (nodeValue K r₁ f.node) = _
    rw [nodeValue_pushExpr_lt K r _ hn]
  simp only
  rw [e₁, e₂]
  exact ⟨hs, h.close hdim PL hY hv hJ⟩

/-! ## Placing a cup -/

/-- **The form of a node with a placed cup** (proof of Lemma 14.23, `Boxes`): for a sound form `f` whose node has the
string `Y₁ Y₂`, the cup of the string of the node `p` of the program is placed at the letter `|Y₁|` of the map
(`placeCup p f.map |Y₁|`) and then of the node; the new node has the sound form with the new map and the same base
vectors. -/
theorem formSound_placeCup {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) {r : Record} {f : BVForm} (hf : r.FormSoundAt K Kt f) {Y₁ Y₂ : Word} (p : ℕ)
    (hY : MagicBlocks.OnWord letters (r.program.word p)) (hv : (nodeValue K r f.node).tgt = Y₁ ++ Y₂)
    (hJ : (nodeValue K r f.map).tgt = (nodeValue K r f.node).tgt) :
    ((r.pushExpr (.placeCup p f.map Y₁.length)).pushExpr (.placeCup p f.node Y₁.length)).FormSoundAt K Kt
      ⟨r.exprs.length + 1, f.right, f.left, r.exprs.length⟩ := by
  obtain ⟨hn, hm, hs, h⟩ := hf
  set r₁ := r.pushExpr (.placeCup p f.map Y₁.length)
  refine ⟨by simp [r₁], by simp [r₁], ?_⟩
  have e₁ : nodeValue K (r₁.pushExpr (.placeCup p f.node Y₁.length)) r.exprs.length =
      NVal.insertOut Y₁.length (NVal.cupOf (r.program.word p)) (nodeValue K r f.map) := by
    rw [nodeValue_pushExpr_lt K r₁ _ (by simp [r₁]), nodeValue_pushExpr_last]
    rfl
  have e₂ : nodeValue K (r₁.pushExpr (.placeCup p f.node Y₁.length)) (r.exprs.length + 1) =
      NVal.insertOut Y₁.length (NVal.cupOf (r.program.word p)) (nodeValue K r f.node) := by
    have l : r.exprs.length + 1 = r₁.exprs.length := by simp [r₁]
    rw [l, nodeValue_pushExpr_last]
    show NVal.insertOut Y₁.length (NVal.cupOf (r.program.word p)) (nodeValue K r₁ f.node) = _
    rw [nodeValue_pushExpr_lt K r _ hn]
  simp only
  rw [e₁, e₂]
  exact ⟨hs, h.placeCup hdim PL hY hv hJ⟩

/-! ## Several nodes -/

/-- **Nodes appended to the expressions**, one after the other. -/
def Record.pushExprs (r : Record) : List ENode → Record
  | [] => r
  | e :: es => (r.pushExpr e).pushExprs es

theorem Record.pushExprs_length (r : Record) : ∀ es : List ENode,
    (r.pushExprs es).exprs.length = r.exprs.length + es.length
  | [] => rfl
  | e :: es => by
    rw [Record.pushExprs, Record.pushExprs_length (r.pushExpr e) es, Record.pushExpr_exprs_length]
    simp only [List.length_cons]
    omega

theorem Record.pushExprs_program (r : Record) : ∀ es : List ENode, (r.pushExprs es).program = r.program
  | [] => rfl
  | e :: es => (Record.pushExprs_program (r.pushExpr e) es).trans rfl

theorem nodeValue_pushExprs_lt (K : RecordKit) : ∀ (r : Record) (es : List ENode) {i : ℕ}, i < r.exprs.length →
    nodeValue K (r.pushExprs es) i = nodeValue K r i
  | r, [], _, _ => rfl
  | r, e :: es, i, hi => by
    rw [Record.pushExprs, nodeValue_pushExprs_lt K (r.pushExpr e) es (by simp; omega), nodeValue_pushExpr_lt K r e hi]

theorem Record.FormSoundAt.pushExprs {K : RecordKit} {Kt : OpenKit} {r : Record} {f : BVForm}
    (h : r.FormSoundAt K Kt f) : ∀ es : List ENode, (r.pushExprs es).FormSoundAt K Kt f
  | [] => h
  | e :: es => (h.pushExpr e).pushExprs es

/-- **The node appended at a given place** has the value of its operation on the nodes before it. -/
theorem nodeValue_pushExprs_at (K : RecordKit) (r : Record) (es : List ENode) (e : ENode) (rest : List ENode) :
    nodeValue K ((r.pushExprs es).pushExpr e |>.pushExprs rest) (r.exprs.length + es.length) =
      e.value K r.program (nodeValue K (r.pushExprs es)) := by
  rw [nodeValue_pushExprs_lt K _ rest (by simp [Record.pushExprs_length]),
    show r.exprs.length + es.length = (r.pushExprs es).exprs.length from (Record.pushExprs_length r es).symm,
    nodeValue_pushExpr_last, Record.pushExprs_program]

theorem Record.pushExprs_append (r : Record) : ∀ (a b : List ENode), r.pushExprs (a ++ b) = (r.pushExprs a).pushExprs b
  | [], _ => rfl
  | e :: a, b => Record.pushExprs_append (r.pushExpr e) a b

theorem Record.pushExprs_snoc (r : Record) (a : List ENode) (e : ENode) (b : List ENode) :
    r.pushExprs (a ++ e :: b) = ((r.pushExprs a).pushExpr e).pushExprs b := by
  rw [Record.pushExprs_append]; rfl

/-- The value of the node at `|r.exprs| + |a|` of `r.pushExprs (a ++ e :: b)`. -/
theorem nodeValue_pushExprs_mid (K : RecordKit) (r : Record) (a : List ENode) (e : ENode) (b : List ENode) :
    nodeValue K (r.pushExprs (a ++ e :: b)) (r.exprs.length + a.length) =
      e.value K r.program (nodeValue K (r.pushExprs a)) := by
  rw [Record.pushExprs_snoc]; exact nodeValue_pushExprs_at K r a e b

/-- The earlier nodes of `r.pushExprs (a ++ b)` keep their values in `r.pushExprs a`. -/
theorem nodeValue_pushExprs_prefix (K : RecordKit) (r : Record) (a b : List ENode) {i : ℕ}
    (hi : i < r.exprs.length + a.length) : nodeValue K (r.pushExprs (a ++ b)) i = nodeValue K (r.pushExprs a) i := by
  rw [Record.pushExprs_append]
  exact nodeValue_pushExprs_lt K _ b (by rw [Record.pushExprs_length]; exact hi)

/-! ## Juxtaposition -/

/-- **The nodes of a juxtaposition** of the nodes of two forms, at the address `n` of the first new node: the tensor
product of their maps, composed with the gathering map at the node `g`, times the fixed scalar `ci`, and then the
juxtaposition of the two nodes; the form of the juxtaposition is `⟨n + 3, R, L, n + 2⟩`. -/
def juxtNodes (n : ℕ) (f₁ f₂ : BVForm) (g ci : ℕ) : List ENode :=
  [.mtensor f₁.map f₂.map, .mcomp g n, .scalar ci (n + 1), .juxt f₁.node f₂.node]

/-- **The form of a juxtaposition** (proof of Lemma 14.23, `Boxes`, juxtaposition): for sound forms `f₁`, `f₂` and a
node `g` of a map `G` of the system that sends the base vectors of the new form to `c` times the four base vectors of
the two forms (`gather`), with the fixed scalar `K.const ci = c⁻¹`, the juxtaposition has the sound form
`⟨n + 3, R, L, n + 2⟩` after `juxtNodes`. -/
theorem formSound_juxt {K : RecordKit} {Kt : OpenKit} (hdim : K.A.dim = Kt.dim) {r : Record} {f₁ f₂ : BVForm}
    (hf₁ : r.FormSoundAt K Kt f₁) (hf₂ : r.FormSoundAt K Kt f₂) {g ci : ℕ} (hg : g < r.exprs.length)
    {R L : Option ℕ} {c : ℂ} (hc : c ≠ 0) (hci : K.const ci = c⁻¹)
    (hv₁ : (nodeValue K r f₁.node).tgt = (nodeValue K r f₁.map).tgt)
    (hv₂ : (nodeValue K r f₂.node).tgt = (nodeValue K r f₂.map).tgt)
    (hG : (nodeValue K r g).tgt = (nodeValue K r f₁.map).src ++ (nodeValue K r f₂.map).src)
    (hbase : (K.baseOf R L).tgt = (nodeValue K r g).src) (hbs : (K.baseOf R L).src = [])
    (gather : SendsM K.A.dim (nodeValue K r g) (K.baseOf R L)
      (NVal.smul c ((K.baseOf f₁.right f₁.left).tensor (K.baseOf f₂.right f₂.left))))
    (natG : NaturalVal Kt (nodeValue K r g)) :
    (r.pushExprs (juxtNodes r.exprs.length f₁ f₂ g ci)).FormSoundAt K Kt
      ⟨r.exprs.length + 3, R, L, r.exprs.length + 2⟩ := by
  obtain ⟨hn₁, hm₁, hb₁, h₁⟩ := hf₁
  obtain ⟨hn₂, hm₂, hb₂, h₂⟩ := hf₂
  set n := r.exprs.length with hn
  set e₀ : ENode := .mtensor f₁.map f₂.map
  set e₁ : ENode := .mcomp g n
  set e₂ : ENode := .scalar ci (n + 1)
  set e₃ : ENode := .juxt f₁.node f₂.node
  have hl : juxtNodes n f₁ f₂ g ci = [e₀, e₁, e₂, e₃] := rfl
  have v₀ : nodeValue K (r.pushExprs [e₀]) n = (nodeValue K r f₁.map).tensor (nodeValue K r f₂.map) := by
    have := nodeValue_pushExprs_mid K r [] e₀ []
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]; rfl
  have v₁ : nodeValue K (r.pushExprs [e₀, e₁]) (n + 1) =
      NVal.comp K.A.dim (nodeValue K r g) ((nodeValue K r f₁.map).tensor (nodeValue K r f₂.map)) := by
    have := nodeValue_pushExprs_mid K r [e₀] e₁ []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    show NVal.comp K.A.dim (nodeValue K (r.pushExprs [e₀]) g) (nodeValue K (r.pushExprs [e₀]) n) = _
    rw [nodeValue_pushExprs_lt K r _ hg, v₀]
  have v₂ : nodeValue K (r.pushExprs [e₀, e₁, e₂]) (n + 2) =
      NVal.smul c⁻¹ (NVal.comp K.A.dim (nodeValue K r g) ((nodeValue K r f₁.map).tensor (nodeValue K r f₂.map))) := by
    have := nodeValue_pushExprs_mid K r [e₀, e₁] e₂ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [this]
    show NVal.smul (K.const ci) (nodeValue K (r.pushExprs [e₀, e₁]) (n + 1)) = _
    rw [hci, v₁]
  have v₃ : nodeValue K (r.pushExprs [e₀, e₁, e₂, e₃]) (n + 3) =
      (nodeValue K r f₁.node).tensor (nodeValue K r f₂.node) := by
    have := nodeValue_pushExprs_mid K r [e₀, e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [this]
    show (nodeValue K (r.pushExprs [e₀, e₁, e₂]) f₁.node).tensor (nodeValue K (r.pushExprs [e₀, e₁, e₂]) f₂.node) = _
    rw [nodeValue_pushExprs_lt K r _ hn₁, nodeValue_pushExprs_lt K r _ hn₂]
  have v₂' : nodeValue K (r.pushExprs [e₀, e₁, e₂, e₃]) (n + 2) =
      NVal.smul c⁻¹ (NVal.comp K.A.dim (nodeValue K r g) ((nodeValue K r f₁.map).tensor (nodeValue K r f₂.map))) := by
    rw [show [e₀, e₁, e₂, e₃] = [e₀, e₁, e₂] ++ [e₃] from rfl,
      nodeValue_pushExprs_prefix K r _ _ (by simp [hn]), v₂]
  rw [hl]
  refine ⟨by rw [Record.pushExprs_length]; simp [hn], by rw [Record.pushExprs_length]; simp [hn], ?_⟩
  show (nodeValue K (r.pushExprs [e₀, e₁, e₂, e₃]) (n + 2)).src = (K.baseOf R L).tgt ∧
    FormOf K.A.dim Kt (nodeValue K (r.pushExprs [e₀, e₁, e₂, e₃]) (n + 3)) (K.baseOf R L)
    (nodeValue K (r.pushExprs [e₀, e₁, e₂, e₃]) (n + 2))
  rw [v₃, v₂']
  exact ⟨hbase.symm, FormOf.juxt_const hdim h₁ h₂ hb₁.symm hb₂.symm hv₁ hv₂ hG hbase hc
    (gather_of_sendsM hbs (by rw [← hb₁]) gather) natG⟩

/-! ## Rotation -/

/-- **The nodes of a rotation** of the node of a form by its first `k` letters, at the address `n`: the fixed scalar
`ci` times the map node `sm` of the snake, and then the rotation of the node; the form of the rotation is
`⟨n + 1, R', L', n⟩`. -/
def rotNodes (f : BVForm) (sm ci k : ℕ) : List ENode := [.scalar ci sm, .rotate f.node k]

/-- **The form of a rotation** (proof of Lemma 14.23, `Boxes`, rotation): for a sound form `f` whose node has the
string `P R`, a map `G : U' P^∨ → P^∨ UB` of the system carrying the base vectors `β'` of the new form across `P^∨`
to `c` times those of `f` (`carry`), and a node `sm` whose value is the snake of `P` with `G` and the map of `f` at
the valid index lists, with the fixed scalar `K.const ci = c⁻¹`, the rotated node has the sound form
`⟨n + 1, R', L', n⟩` after `rotNodes`. -/
theorem formSound_rotate {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) {r : Record} {f : BVForm} (hf : r.FormSoundAt K Kt f) {sm ci : ℕ}
    {P R U' : Word} {G : NVal} {R' L' : Option ℕ} {c : ℂ} (hc : c ≠ 0)
    (hci : K.const ci = c⁻¹) (hP : MagicBlocks.OnWord letters P)
    (hv : (nodeValue K r f.node).tgt = P ++ R) (hJ : (nodeValue K r f.map).tgt = P ++ R)
    (hbs : (K.baseOf f.right f.left).src = [])
    (hG : G.src = U' ++ WordNode.dualWord P) (hGt : G.tgt = WordNode.dualWord P ++ (nodeValue K r f.map).src)
    (hb' : (K.baseOf R' L').tgt = U') (hb's : (K.baseOf R' L').src = [])
    (carry : SendsM K.A.dim G ((K.baseOf R' L').tensor (identVal (WordNode.dualWord P)))
      (NVal.smul c ((identVal (WordNode.dualWord P)).tensor (K.baseOf f.right f.left))))
    (natG : NaturalVal Kt G)
    (hsms : (nodeValue K r sm).src = U')
    (hsmt : (nodeValue K r sm).tgt = R ++ WordNode.dualWord (WordNode.dualWord P))
    (hsmf : ∀ o i, Valid K.A.dim (R ++ WordNode.dualWord (WordNode.dualWord P)) o → Valid K.A.dim U' i →
      (nodeValue K r sm).f o i = (snakeVal K.A.dim U' (WordNode.dualWord P) R G (nodeValue K r f.map)).f o i) :
    (r.pushExprs (rotNodes f sm ci P.length)).FormSoundAt K Kt ⟨r.exprs.length + 1, R', L', r.exprs.length⟩ := by
  obtain ⟨hn, hm, hb, h⟩ := hf
  set n := r.exprs.length with hn'
  have v₀ : nodeValue K (r.pushExprs [.scalar ci sm, .rotate f.node P.length]) n =
      NVal.smul c⁻¹ (nodeValue K r sm) := by
    rw [show [ENode.scalar ci sm, .rotate f.node P.length] = [] ++ [.scalar ci sm] ++ [.rotate f.node P.length] from rfl,
      nodeValue_pushExprs_prefix K r _ _ (by simp [hn'])]
    have := nodeValue_pushExprs_mid K r [] (.scalar ci sm) []
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [List.nil_append, this]
    show NVal.smul (K.const ci) (nodeValue K r sm) = _
    rw [hci]
  have v₁ : nodeValue K (r.pushExprs [.scalar ci sm, .rotate f.node P.length]) (n + 1) =
      NVal.rotateOut P.length (nodeValue K r f.node) := by
    have := nodeValue_pushExprs_mid K r [.scalar ci sm] (.rotate f.node P.length) []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    show NVal.rotateOut P.length (nodeValue K (r.pushExprs [.scalar ci sm]) f.node) = _
    rw [nodeValue_pushExprs_lt K r _ hn]
  refine ⟨by rw [rotNodes, Record.pushExprs_length]; simp [hn'], by rw [rotNodes, Record.pushExprs_length]; simp [hn'], ?_⟩
  show (nodeValue K (r.pushExprs [.scalar ci sm, .rotate f.node P.length]) n).src = (K.baseOf R' L').tgt ∧
    FormOf K.A.dim Kt (nodeValue K (r.pushExprs [.scalar ci sm, .rotate f.node P.length]) (n + 1))
    (K.baseOf R' L') (nodeValue K (r.pushExprs [.scalar ci sm, .rotate f.node P.length]) n)
  rw [v₀, v₁]
  refine ⟨hsms.trans hb'.symm, ?_⟩
  have fr := FormOf.rotate_const hdim PL h hP hv hJ hb.symm hG hGt hb' hc
    (carry_of_sendsM hG hGt hb's hb' hbs carry) natG
  refine fr.congr_map hdim ?_ hsms hsmt fun o i vo vi => ?_
  · show (nodeValue K r f.node).tgt.drop P.length ++ (nodeValue K r f.node).tgt.take P.length =
      R ++ WordNode.dualWord (WordNode.dualWord P)
    rw [hv, List.drop_left, List.take_left, dualWord_dualWord]
  · show c⁻¹ * (nodeValue K r sm).f o i = c⁻¹ * _
    rw [hsmf o i vo vi]

/-- **The value of the map node of a rotation** (`ENode.rotMap`): for transports `π_R : AR' Q → Q AR` and
`π_L : AL' Q → Q AL` at `tR` and `tL` and the map `J : UB → P R` at `j`, with `k = |Q| = |P|`, the snake of `P` with
`rotG`. -/
theorem value_rotMap (K : RecordKit) (ws : WordProgram) (env : ℕ → NVal) {tR tL j k : ℕ} {Q AR' AL' AR AL P R : Word}
    (hTRs : (env tR).src = AR' ++ Q) (hTRt : (env tR).tgt = Q ++ AR) (hTLs : (env tL).src = AL' ++ Q)
    (hTLt : (env tL).tgt = Q ++ AL) (hJ : (env j).tgt = P ++ R) (hk : Q.length = k) (hP : P.length = k) :
    (ENode.rotMap tR tL j k).value K ws env =
      snakeVal K.A.dim (AR' ++ AL') Q R (rotG K.A.dim (env tR) (env tL) AR' AL) (env j) := by
  have e1 : (env tR).tgt.take k = Q := by rw [hTRt, ← hk, List.take_left]
  have e2 : (env tR).src.take ((env tR).src.length - k) = AR' := by
    rw [hTRs, List.length_append, ← hk, Nat.add_sub_cancel, List.take_left]
  have e3 : (env tL).tgt.drop k = AL := by rw [hTLt, ← hk, List.drop_left]
  have e5 : (env j).tgt.drop k = R := by rw [hJ, ← hP, List.drop_left]
  have e4 : (AR' ++ (env tL).src).take ((AR' ++ (env tL).src).length - k) = AR' ++ AL' := by
    rw [hTLs, ← List.append_assoc, List.length_append, ← hk, Nat.add_sub_cancel, List.take_left]
  simp only [ENode.value, e1, e2, e3, e5]
  show NVal.mk ((AR' ++ (env tL).src).take ((AR' ++ (env tL).src).length - k)) _ _ = _
  rw [e4]
  rfl

/-! ## Generated maps -/

/-- **A class of maps closed under the operations of the form rules** (series, parallel, the identities on strings of
the listed letters, scalar multiples, the pairing of a string of the listed letters with its dual, the cup of such a
string, and agreement at the valid index lists): the maps of the system that are generated, read at the kit. -/
structure MapClosure (dim : ℕ → ℕ) (letters : List ℕ) (Gen : NVal → Prop) : Prop where
  congr : ∀ {A B : NVal}, A.src = B.src → A.tgt = B.tgt →
    (∀ o i, Valid dim A.tgt o → Valid dim A.src i → A.f o i = B.f o i) → Gen A → Gen B
  comp : ∀ {A B : NVal}, A.tgt = B.src → Gen A → Gen B → Gen (NVal.comp dim A B)
  tensor : ∀ {A B : NVal}, Gen A → Gen B → Gen (A.tensor B)
  ident : ∀ W : Word, MagicBlocks.OnWord letters W → Gen (identVal W)
  smul : ∀ (c : ℂ) {A : NVal}, Gen A → Gen (NVal.smul c A)
  close : ∀ {A : NVal} {Y₁ Y Y₂ : Word}, MagicBlocks.OnWord letters Y →
    A.tgt = Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂) → Gen A → Gen (NVal.closeOut dim Y₁.length Y.length A)
  cup : ∀ {A : NVal} {Y₁ Y₂ Y : Word}, MagicBlocks.OnWord letters Y → A.tgt = Y₁ ++ Y₂ → Gen A →
    Gen (NVal.insertOut Y₁.length (NVal.cupOf Y) A)

section Gen

variable {dim : ℕ → ℕ} {letters : List ℕ} {Gen : NVal → Prop}

theorem MapClosure.onWord_dual {Y : Word} (hY : MagicBlocks.OnWord letters Y) :
    MagicBlocks.OnWord letters (WordNode.dualWord Y) := by
  intro x hx
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hY y hy

/-- The gathering map composed with the tensor product of the maps of the parts, times a scalar, is generated. -/
theorem MapClosure.juxt (M : MapClosure dim letters Gen) {G J₁ J₂ : NVal} (c : ℂ)
    (hG : G.tgt = (J₁.tensor J₂).src) (gG : Gen G) (g₁ : Gen J₁) (g₂ : Gen J₂) :
    Gen (NVal.smul c (NVal.comp dim G (J₁.tensor J₂))) :=
  M.smul c (M.comp hG gG (M.tensor g₁ g₂))

/-- The carrying map of a rotation is generated when its transports are. -/
theorem MapClosure.rotG (M : MapClosure dim letters Gen) {TR TL : NVal} {AR' AL Q AR : Word}
    (hAR' : MagicBlocks.OnWord letters AR') (hAL : MagicBlocks.OnWord letters AL)
    (hTRs : TR.src = AR' ++ Q) (hTLt : TL.tgt = Q ++ AL) (gR : Gen TR) (gL : Gen TL) :
    Gen (rotG dim TR TL AR' AL) := by
  refine M.comp ?_ (M.tensor (M.ident AR' hAR') gL) (M.tensor gR (M.ident AL hAL))
  show AR' ++ TL.tgt = TR.src ++ AL
  rw [hTLt, hTRs, List.append_assoc]

/-- **The snake of a rotation is generated** when `G` and `J` are: it agrees with `snakeComposite`. -/
theorem MapClosure.snake (M : MapClosure dim letters Gen) {U' Q P R : Word} {G J : NVal}
    (hQP : WordNode.dualWord Q = P) (hQ : MagicBlocks.OnWord letters Q) (hU : MagicBlocks.OnWord letters U')
    (hG : G.src = U' ++ Q) (hGt : G.tgt = Q ++ J.src) (hJ : J.tgt = P ++ R) (gG : Gen G) (gJ : Gen J) :
    Gen (snakeVal dim U' Q R G J) := by
  have hP : MagicBlocks.OnWord letters P := hQP ▸ MapClosure.onWord_dual hQ
  have gJq : Gen (NVal.closeOut dim ([] : Word).length Q.length ((identVal Q).tensor J)) :=
    M.close (Y₁ := []) (Y₂ := R) hQ (by show Q ++ J.tgt = _; rw [hJ, ← hQP]; simp)
      (M.tensor (M.ident Q hQ) gJ)
  have gX : Gen (NVal.comp dim G (NVal.closeOut dim 0 Q.length ((identVal Q).tensor J))) :=
    M.comp (by rw [hGt]; rfl) gG gJq
  have gC : Gen (NVal.insertOut U'.length (NVal.cupOf Q) (identVal U')) :=
    M.cup (Y₁ := U') (Y₂ := []) hQ (by simp [identVal]) (M.ident U' hU)
  have gS : Gen (snakeComposite dim U' Q P G J) := by
    refine M.comp ?_ gC (M.tensor gX (M.ident P hP))
    show U'.take U'.length ++ (Q ++ WordNode.dualWord Q) ++ U'.drop U'.length = G.src ++ P
    rw [hG, hQP]; simp
  refine M.congr (snakeComposite_src dim U' Q P G J) (snakeComposite_tgt hQP hJ) (fun o i vo vi => ?_) gS
  rw [snakeComposite_tgt hQP hJ, hQP] at vo
  exact snakeComposite_f hQP hG hGt hJ o i vo vi

end Gen

end SymPlGH.Paper.Section14Record
