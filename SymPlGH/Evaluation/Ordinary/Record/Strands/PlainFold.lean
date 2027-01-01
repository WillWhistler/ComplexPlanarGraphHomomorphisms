module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainAbsorb

/-!
# The fold of the grade projectors of the plain roles

See Lemmas 17.27 and 17.19.

A guarded role (a line exchange among them) is read between the projectors of the readers of its group (`HRoleP`). A
collected block is read after the grade projector of its sort input at the tag of the reference it carries
(`HPlainP`), and commutes with the grade projector of that tag on its sort wire (`PlainComm`). The fold carries one of two states.

* **The normal state** (`NormalQ`): the configured blocks evaluate as the blocks, and at every sort position of the
  word the evaluated prefix is fixed by the grade projector at the tag of the reference of the position. A guarded
  group keeps it (`guarded_stepQ`): its input readers absorb the projectors of its role on the right, its output readers
  those on the left and establish the fixed positions of its output; the positions away from the group keep theirs, the
  layers commuting with projectors away from their middle. A plain group keeps it (`plain_stepN`): the prefix absorbs
  the grade projector of its sort input, and the role carries it to its sort output.
* **The carried state** (`CarryQ`): before the first reader the word has one sort letter, the even letter of the
  root, whose reference carries the tag of the first reader, and the configured blocks evaluate as the blocks after a
  power of the grade projector of that tag at its position. Each leading block adds a factor and carries the power
  along the even wire, the swaps leave it (`plain_stepCarry`); the first guarded group reads the even letter first, and
  its reader absorbs every power of the projector (`guarded_stepCarry`).

From the root the groups end in the normal state, or in the carried state with a word that is not empty when they are
all plain (`groups_from_root`). The layers of the compiled expression end at the empty word, so its configured blocks
evaluate as the blocks (`lvalB_plain_compiled`). Plain groups keep the even letter of the root (`run_plain_ne_nil`), so
the groups of a run that ends at the empty word contain a guarded group.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open scoped BigOperators Kronecker

/-! ## Positions moved by a layer -/

/-- The position `j'` of the word after a layer at `pos` replacing `n` letters by `n'` letters is the position `j` of
the word before it, away from the layer. -/
def Moved (pos n n' j j' : ℕ) : Prop := (j < pos ∧ j' = j) ∨ (pos + n ≤ j ∧ j' + n = j + n')

/-- Positions outside the replaced interval have a moved preimage. -/
theorem exists_moved (pos n n' j' : ℕ) (h : j' < pos ∨ pos + n' ≤ j') : ∃ j, Moved pos n n' j j' := by
  rcases h with h | h
  · exact ⟨j', Or.inl ⟨h, rfl⟩⟩
  · exact ⟨j' + n - n', Or.inr ⟨by omega, by omega⟩⟩

/-- The entries of a spliced list at moved positions. -/
theorem splice_getElem?_moved {α : Type} (l mid : List α) (pos n : ℕ) (hn : pos + n ≤ l.length) {j j' : ℕ}
    (hm : Moved pos n mid.length j j') : (l.take pos ++ mid ++ l.drop (pos + n))[j']? = l[j]? := by
  rcases hm with ⟨h1, rfl⟩ | ⟨h1, h2⟩
  · exact splice_getElem?_left l mid pos n h1 (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, j = pos + n + m := ⟨j - pos - n, by omega⟩
    obtain rfl : j' = pos + mid.length + m := by omega
    exact splice_getElem?_right l mid pos n m (by omega)

/-- The entries of a spliced list at moved positions, with a default. -/
theorem splice_getD_moved {α : Type} (l mid : List α) (pos n : ℕ) (hn : pos + n ≤ l.length) {j j' : ℕ}
    (hm : Moved pos n mid.length j j') (d : α) :
    (l.take pos ++ mid ++ l.drop (pos + n)).getD j' d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, splice_getElem?_moved l mid pos n hn hm]

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin T.letters → ℕ}
  (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ) (f : ℕ → TagRefs) (d : TagRefs)

/-! ## The readers of the ports of a role -/

/-- The readers of the sort ports of a word at the position `pos` sit inside the word. -/
theorem shifted_pos (w : List (CompiledLetter N)) (pos : ℕ) :
    ∀ ℓ ∈ (portReaders (W := W) w).map (fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W)),
      pos ≤ ℓ.pos ∧ ℓ.pos < pos + w.length := by
  intro ℓ hℓ
  obtain ⟨ℓ', hℓ', rfl⟩ := List.mem_map.1 hℓ
  have := portReaders_lt w ℓ' hℓ'
  exact ⟨Nat.le_add_right _ _, by show pos + ℓ'.pos < pos + w.length; omega⟩

/-- The positions of the shifted port readers. -/
theorem shifted_getElem_pos (w : List (CompiledLetter N)) (pos m : ℕ)
    (hm : m < ((portReaders (W := W) w).map (fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W))).length) :
    (((portReaders (W := W) w).map (fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W)))[m]'hm).pos =
      pos + ((sortPorts w)[m]'(by simpa [portReaders] using hm)).1 := by
  simp [portReaders]

/-- **A sort position of a word is the position of one of the readers of its sort ports.** -/
theorem mem_shifted_of_sortC (w : List (CompiledLetter N)) (pos o : ℕ) {a : CompiledLetter N} (ho : w[o]? = some a)
    (ha : sortC a = true) :
    ∃ (m : ℕ) (hm : m < ((portReaders (W := W) w).map (fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W))).length),
      (((portReaders (W := W) w).map (fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W)))[m]'hm).pos = pos + o := by
  obtain ⟨m, hm, hmo⟩ := List.getElem_of_mem (mem_sortPorts_of_sortC ho ha)
  refine ⟨m, by simpa [portReaders] using hm, ?_⟩
  rw [shifted_getElem_pos]
  simp [hmo]

/-- A guarded role has a sort input. -/
theorem guarded_sortPorts (k : CompiledRole N W) (hk : isGuardedRole k = true) :
    ∃ p ps, sortPorts k.input = p :: ps := by
  cases k <;> simp_all [isGuardedRole, sortPorts, CompiledRole.input]

/-- Embedding the identity family gives the identity family. -/
theorem emb_one (m len : ℕ) : PosFam.emb m len (1 : PosFam dim) = 1 := by
  funext k
  simp only [PosFam.emb]
  split_ifs <;> rfl

/-- Position families concentrated at one position multiply there. -/
theorem single_mul_single (j : ℕ) (M M' : ∀ x : Fin T.letters, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) :
    PosFam.single j M * PosFam.single j M' = PosFam.single j (M * M') := by
  funext k
  rw [Pi.mul_apply]
  by_cases hk : k = j
  · simp only [PosFam.single, hk, ↓reduceIte]
  · simp only [PosFam.single, hk, ↓reduceIte, mul_one]

/-- The zeroth power of a family at one position. -/
theorem single_pow_zero (j : ℕ) (M : ∀ x : Fin T.letters, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) :
    PosFam.single j (M ^ 0) = (1 : PosFam dim) := by
  funext k
  simp only [PosFam.single, pow_zero]
  split_ifs <;> rfl

/-- The `(n + 1)`th power of a family at one position. -/
theorem single_pow_succ (j : ℕ) (M : ∀ x : Fin T.letters, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) (n : ℕ) :
    PosFam.single j (M ^ (n + 1)) = PosFam.single j (M ^ n) * PosFam.single j M := by
  rw [single_mul_single, pow_succ]

/-- **An operator commuting with the lifts of a projector at two positions commutes with the lifts of its powers.** -/
theorem liftPos_single_pow_comm {u v : List (Fin T.letters)}
    (X : Matrix (LabelProp.Path Λ v × WordIdx dim v) (LabelProp.Path Λ u × WordIdx dim u) ℂ) (j j' : ℕ)
    (M : ∀ x : Fin T.letters, Matrix (Fin (dim x)) (Fin (dim x)) ℂ)
    (h : liftPos Λ v (PosFam.single j' M) * X = X * liftPos Λ u (PosFam.single j M)) :
    ∀ n, liftPos Λ v (PosFam.single j' (M ^ n)) * X = X * liftPos Λ u (PosFam.single j (M ^ n))
  | 0 => by rw [single_pow_zero, single_pow_zero, liftPos_one, liftPos_one, Matrix.one_mul, Matrix.mul_one]
  | n + 1 => by
    rw [single_pow_succ, single_pow_succ, ← liftPos_mul, ← liftPos_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
      liftPos_single_pow_comm X j j' M h n, Matrix.mul_assoc]

/-- **A matrix absorbing the lift of a projector on the right absorbs the lifts of its powers.** -/
theorem mul_liftPos_single_pow {u : List (Fin T.letters)} {X : Type}
    (S : Matrix X (LabelProp.Path Λ u × WordIdx dim u) ℂ) (j : ℕ)
    (M : ∀ x : Fin T.letters, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) (h : S * liftPos Λ u (PosFam.single j M) = S) :
    ∀ n, S * liftPos Λ u (PosFam.single j (M ^ n)) = S
  | 0 => by rw [single_pow_zero, liftPos_one, Matrix.mul_one]
  | n + 1 => by rw [single_pow_succ, ← liftPos_mul, ← Matrix.mul_assoc, mul_liftPos_single_pow S j M h n, h]

/-- A plain role has at most one sort port on its output. -/
theorem plain_out_ports (k : CompiledRole N W) (hk : isPlain k = true) :
    (sortPorts (k.output ρ.words)).length ≤ 1 := by
  rcases plain_cases k hk with ⟨ℓ, ℓ', rfl⟩ | ⟨w, rfl⟩
  · simp [sortPorts, CompiledRole.output]
  · rw [show (CompiledRole.block (N := N) w).output ρ.words =
      (ρ.words w).map CompiledLetter.ofLine ++ [CompiledLetter.even] from rfl, sortPorts_lines_even]
    simp

/-- The projectors at one tag of at most one reader layer are the projector at the position of the layer. -/
theorem portProj_const_of_le_one (Q : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ) (τ : ℕ)
    (Ls : List (Layer N W)) (hLs : Ls.length ≤ 1) (j : ℕ) (hj : j ∈ Ls.map Layer.pos) :
    portProj Q Ls (fun _ => τ) = PosFam.single j (projAt Q τ) := by
  match Ls, hLs, hj with
  | [], _, hj => exact absurd hj (by simp)
  | [ℓ], _, hj =>
    rw [List.map_cons, List.map_nil, List.mem_singleton] at hj
    subst hj
    show PosFam.single ℓ.pos (projAt Q τ) * 1 = _
    exact mul_one _
  | _ :: _ :: _, hLs, _ => exact absurd hLs (by simp)

/-! ## The hypotheses of the fold -/

/-- The references of the coupons after a prefix are those of the rule along the layers `Ls` that follow it, from the
references `rs` of the positions of its word. -/
def HfR (Ls : List (Layer N W)) {w₀ w : List (CompiledLetter N)}
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) (i t : ℕ) (rs : List TagRef) : Prop :=
  ∃ w' : List (CompiledLetter N),
    ∀ j, f (i + couponCount e + j) = (layerRefsS ρ (stdConfig ρ.words) Ls w' rs (t + tagCount e)).getD j d

/-- **A plain role is its role after the grade projector of its sort input**, at the tag of the reference it carries,
at label paths with common end labels. -/
def HPlainP (B B' : Blocks (T := T) Λ dim) (k : CompiledRole N W) : Prop :=
  ∀ (inR : List TagRef) (tt : ℕ) p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    B' (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) p q =
      B (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) p q *
        posOp ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))
          (portProj Pg (portReaders (W := W) k.input) (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2))

/-- **A plain role commutes with the grade projector of its sort wire**, at the tag of the reference it carries, at
label paths with common end labels: the projector on its sort input becomes the projector on its sort output. -/
def PlainComm (B : Blocks (T := T) Λ dim) (k : CompiledRole N W) : Prop :=
  ∀ (inR : List TagRef) (tt : ℕ) p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    B (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) p q *
        posOp ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))
          (portProj Pg (portReaders (W := W) k.input) (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2)) =
      posOp ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))
          (portProj Pg (portReaders (W := W) (k.output ρ.words))
            (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2)) *
        B (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) p q

/-- **The normal state** of the fold: the configured blocks evaluate as the blocks, and the sort positions are fixed by
the grade projectors at the tags of their references. -/
def NormalQ (B B' : Blocks (T := T) Λ dim) {w₀ w : List (CompiledLetter N)}
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) (i t : ℕ) (rs : List TagRef) : Prop :=
  lvalB B' (decorate f e i t) = lvalB B (decorate f e i t) ∧ SortFixed ρ Pg w rs (lvalB B (decorate f e i t))

/-- **The carried state** of the fold before the first reader: the word has one sort letter, the even letter at `pA`,
whose reference carries the tag of the first reader; the configured blocks evaluate as the blocks after a power of the
grade projector of that tag at `pA`. -/
def CarryQ (B B' : Blocks (T := T) Λ dim) {w₀ w : List (CompiledLetter N)}
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) (i t : ℕ) (rs : List TagRef) : Prop :=
  ∃ pA, w[pA]? = some .even ∧ (∀ j a, w[j]? = some a → sortC a = true → j = pA) ∧
    (rs.getD pA (false, 0)).2 = t + tagCount e ∧ ∃ n : ℕ,
      lvalB B' (decorate f e i t) =
        liftPos Λ (w.map ρ.letter) (PosFam.single pA (projAt Pg (t + tagCount e) ^ n)) * lvalB B (decorate f e i t)

/-! ## Guarded groups -/

/-- **A guarded group keeps the normal state**: when the configured blocks evaluate before it as the blocks after an
operator absorbed by one of its input readers, and the prefix is fixed at the sort positions away from its input. -/
theorem guarded_stepQ {B B' : Blocks (T := T) Λ dim} (pos : ℕ) (k : CompiledRole N W)
    (hB : ReaderAbsorbs (roleProj P Pg k) B) (hBg : ReaderAbsorbs Pg B)
    (hRB : ∀ (x : Fin T.letters) (t : ℕ), B' (Fin.natAdd T.signature.coupons x, readerRefs t) =
      B (Fin.natAdd T.signature.coupons x, readerRefs t))
    (hk : HRoleP ρ (roleProj P Pg k) (stdConfig ρ.words) B B' k) (w₀ : List (CompiledLetter N))
    (rest : List (Layer N W)) (w : List (CompiledLetter N)) (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
    (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)) (i t : ℕ)
    (rs : List TagRef)
    (h : (Group.layers ρ.words (.guarded pos k) ++ rest).foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩)
    (hf : HfR ρ f d (Group.layers ρ.words (.guarded pos k) ++ rest) e i t rs) (hlen : rs.length = w.length)
    (F : PosFam dim)
    (hF : F = 1 ∨ ∃ (m : ℕ) (hm : m < (sortPorts k.input).length) (n : ℕ),
      F = PosFam.single (pos + ((sortPorts k.input)[m]'hm).1) (projAt Pg (t + tagCount e + m) ^ n))
    (hag : lvalB B' (decorate f e i t) = liftPos Λ (w.map ρ.letter) F * lvalB B (decorate f e i t))
    (hfix : ∀ j a, w[j]? = some a → sortC a = true → (j < pos ∨ pos + k.input.length ≤ j) →
      liftPos Λ (w.map ρ.letter) (refProj Pg rs j) * lvalB B (decorate f e i t) = lvalB B (decorate f e i t)) :
    ∃ (w₂ : List (CompiledLetter N)) (e₂ : Expr T.signature (w₀.map ρ.letter) (w₂.map ρ.letter))
      (rs₂ : List TagRef), rest.foldl (buildStep ρ w₀) (some ⟨w₂, e₂⟩) = some ⟨w', e'⟩ ∧
        HfR ρ f d rest e₂ i t rs₂ ∧ rs₂.length = w₂.length ∧ NormalQ ρ Pg f B B' e₂ i t rs₂ := by
  classical
  set Lin := (portReaders (W := W) k.input).map fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W) with hLin
  set Lout := (portReaders (W := W) (k.output ρ.words)).map fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W) with hLout
  have hl : Group.layers ρ.words (.guarded pos k) ++ rest = Lin ++ (⟨pos, .role k⟩ :: (Lout ++ rest)) := by
    rw [layers_guarded, hLin, hLout]; simp
  rw [hl] at h hf
  rw [List.foldl_append] at h
  obtain ⟨wr, hfj⟩ := hf
  cases hin : Lin.foldl (buildStep ρ w₀) (some ⟨w, e⟩) with
  | none => rw [hin, foldl_none] at h; exact absurd h (by simp)
  | some p₁ =>
  obtain ⟨w₁, e₁⟩ := p₁
  rw [hin] at h
  have hw₁ : w₁ = w := readers_word ρ w₀ Lin (reads_shifted (N := N) _ _) w e w₁ e₁ hin
  subst w₁
  obtain ⟨S₁, hS₁a, hS₁b, hS₁c, hS₁d⟩ := readers_segQ ρ f hRB w₀ Lin (reads_shifted (N := N) _ _) w e w e₁ i t hin
  obtain ⟨hc₁, ht₁⟩ := readers_counts ρ w₀ Lin (reads_shifted (N := N) _ _) w e w e₁ hin
  have hrs₁ := layerRefsS_setReads ρ (stdConfig ρ.words) Lin (⟨pos, .role k⟩ :: (Lout ++ rest))
    (reads_shifted (N := N) _ _) wr rs (t + tagCount e)
  set rs₁ := setReads Lin rs (t + tagCount e) with hrs₁def
  have hlen₁ : rs₁.length = w.length := by rw [hrs₁def, setReads_length, hlen]
  simp only [List.foldl_cons] at h
  have hfit : (⟨pos, .role k⟩ : Layer N W).Fits w := by
    by_contra hfit
    have hstep : buildStep ρ w₀ (some ⟨w, e₁⟩) ⟨pos, .role k⟩ = none := by simp [buildStep, hfit]
    rw [hstep, foldl_none] at h
    exact absurd h (by simp)
  have hposw : pos + k.input.length ≤ w.length := hfit.1
  simp only [buildStep, hfit, ↓reduceDIte] at h
  rw [List.foldl_append] at h
  set w₂ := Layer.apply ρ.words ⟨pos, .role k⟩ w with hw₂
  set X := castExpr (v' := w₂.map ρ.letter)
    (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
    (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role (N := N) k).input.length)) (.role k)) with hX
  have hlenw₂ : w₂.length = w.length - k.input.length + (k.output ρ.words).length :=
    splice_length w (k.output ρ.words) pos k.input.length hposw
  cases hout : Lout.foldl (buildStep ρ w₀) (some ⟨w₂, Expr.comp e₁ X⟩) with
  | none => rw [hout, foldl_none] at h; exact absurd h (by simp)
  | some p₃ =>
  obtain ⟨w₃, e₃⟩ := p₃
  rw [hout] at h
  have hw₃ : w₃ = w₂ := readers_word ρ w₀ Lout (reads_shifted (N := N) _ _) _ _ w₃ e₃ hout
  subst w₃
  obtain ⟨S₂, hS₂a, hS₂b, hS₂c, hS₂d⟩ := readers_segQ ρ f hRB w₀ Lout (reads_shifted (N := N) _ _) _ _ w₂ e₃ i t
    hout
  obtain ⟨hc₃, ht₃⟩ := readers_counts ρ w₀ Lout (reads_shifted (N := N) _ _) _ _ w₂ e₃ hout
  have hcX : couponCount X = 1 := (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.role k))
  have htX : tagCount X = 0 := (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.role k))
  have hf₁ : ∀ j, f (i + couponCount e₁ + j) =
      (layerRefsS ρ (stdConfig ρ.words) (⟨pos, .role k⟩ :: (Lout ++ rest)) wr rs₁ (t + tagCount e₁)).getD j d := by
    intro j
    rw [hc₁, ht₁, ← add_assoc, ← hrs₁]
    exact hfj j
  have href : f (i + couponCount e₁) =
      (stdConfig ρ.words).refs k (inRefs pos k.input.length rs₁) (t + tagCount e₁) := by
    have := hf₁ 0
    rw [add_zero] at this
    rw [this]
    simp [layerRefsS]
  have hLinlen : Lin.length = nIn k := by rw [hLin, portReaders_length]; rfl
  have hR := role_layerP ρ f (B := B) (B' := B') k (w.take pos)
    (w.drop (pos + (LayerOp.role (N := N) k).input.length))
    (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl (i + couponCount e₁)
    (t + tagCount e₁)
    (portProj (roleProj P Pg k) (portReaders (W := W) (k.output ρ.words)) (fun j => t + tagCount e₁ + j))
    (portProj (roleProj P Pg k) (portReaders (W := W) k.input) (fun m => t + tagCount e₁ - nIn k + m))
    (fun p q h0 hl => by rw [href]; exact hk _ _ p q h0 hl)
  rw [take_length_of_fits ρ hfit, emb_portProj (roleProj P Pg k) pos _ _ _ (portReaders_lt _),
    emb_portProj (roleProj P Pg k) pos _ _ _ (portReaders_lt _)] at hR
  set XB := lvalB B (decorate f X (i + couponCount e₁) (t + tagCount e₁)) with hXB
  set E := lvalB B (decorate f e i t) with hE
  have hR' : lvalB B' (decorate f X (i + couponCount e₁) (t + tagCount e₁)) =
      liftPos Λ (w₂.map ρ.letter) (portProj (roleProj P Pg k) Lout (fun j => t + tagCount e₁ + j)) * XB *
        liftPos Λ (w.map ρ.letter) (portProj (roleProj P Pg k) Lin (fun m => t + tagCount e₁ - nIn k + m)) := hR
  have hQin : liftPos Λ (w.map ρ.letter) (portProj (roleProj P Pg k) Lin (fun m => t + tagCount e₁ - nIn k + m)) *
      S₁ = S₁ := by
    have hc : portProj (roleProj P Pg k) Lin (fun m => t + tagCount e₁ - nIn k + m) =
        portProj (roleProj P Pg k) Lin (fun m => t + tagCount e + m) :=
      portProj_congr (roleProj P Pg k) Lin fun m _ => by rw [ht₁, hLinlen]; omega
    rw [hc]
    exact (portProj_absorb (roleProj P Pg k) S₁ Lin _
      fun m hm => hS₁d (roleProj P Pg k) hB (portReaders_nodup _ _) m hm).1
  have hQout : S₂ * liftPos Λ (w₂.map ρ.letter) (portProj (roleProj P Pg k) Lout (fun j => t + tagCount e₁ + j)) =
      S₂ := by
    have hc : portProj (roleProj P Pg k) Lout (fun j => t + tagCount e₁ + j) =
        portProj (roleProj P Pg k) Lout (fun j => t + tagCount (Expr.comp e₁ X) + j) :=
      portProj_congr (roleProj P Pg k) Lout fun m _ => by
        show t + tagCount e₁ + m = t + (tagCount e₁ + tagCount X) + m
        rw [htX, add_zero]
    rw [hc]
    exact (portProj_absorb (roleProj P Pg k) S₂ Lout _
      fun m hm => hS₂d (roleProj P Pg k) hB (portReaders_nodup _ _) m hm).2
  have hS₁F : S₁ * liftPos Λ (w.map ρ.letter) F = S₁ := by
    rcases hF with rfl | ⟨m, hm, n, rfl⟩
    · rw [liftPos_one, Matrix.mul_one]
    · have hm' : m < Lin.length := by rw [hLin, portReaders_length]; exact hm
      have hpos : (Lin[m]'hm').pos = pos + ((sortPorts k.input)[m]'hm).1 := shifted_getElem_pos k.input pos m hm'
      have h1 := (hS₁d Pg hBg (portReaders_nodup _ _) m hm').2
      rw [hpos] at h1
      exact mul_liftPos_single_pow S₁ _ _ h1 n
  have hagr : lvalB B' (decorate f (Expr.comp e₁ X) i t) =
      liftPos Λ (w₂.map ρ.letter) (portProj (roleProj P Pg k) Lout (fun j => t + tagCount e₁ + j)) *
        lvalB B (decorate f (Expr.comp e₁ X) i t) := by
    show lvalB B' (decorate f X (i + couponCount e₁) (t + tagCount e₁)) * lvalB B' (decorate f e₁ i t) =
      _ * (XB * lvalB B (decorate f e₁ i t))
    rw [hR', hS₁b, hS₁a, hag, ← Matrix.mul_assoc S₁, hS₁F, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ S₁, hQin]
  have hE₃ : lvalB B (decorate f e₃ i t) = S₂ * (XB * (S₁ * E)) := by
    rw [hS₂a]
    show S₂ * (XB * lvalB B (decorate f e₁ i t)) = _
    rw [hS₁a]
  set rs₂ := rs₁.take pos ++ (stdConfig ρ.words).out k (inRefs pos k.input.length rs₁) (t + tagCount e₁) ++
    rs₁.drop (pos + k.input.length) with hrs₂
  have hlen₂ : rs₂.length = w₂.length := by
    rw [hrs₂, splice_length _ _ _ _ (by rw [hlen₁]; exact hposw), stdConfig_out_length, hlen₁, hlenw₂]
  refine ⟨w₂, e₃, setReads Lout rs₂ (t + tagCount e₁), h, ⟨Layer.apply ρ.words ⟨pos, .role k⟩ wr, fun j => ?_⟩,
    by rw [setReads_length, hlen₂], ?_⟩
  · have h1 := hf₁ (j + 1)
    simp only [layerRefsS, List.getD_cons_succ] at h1
    rw [layerRefsS_setReads ρ (stdConfig ρ.words) Lout rest (reads_shifted (N := N) _ _)] at h1
    rw [hc₃, ht₃]
    have e1 : i + couponCount (Expr.comp e₁ X) + j = i + couponCount e₁ + (j + 1) := by
      show i + (couponCount e₁ + couponCount X) + j = _
      rw [hcX]; ring
    have e2 : t + (tagCount (Expr.comp e₁ X) + Lout.length) = t + tagCount e₁ + Lout.length := by
      show t + (tagCount e₁ + tagCount X + Lout.length) = _
      rw [htX]; ring
    rw [e1, e2]
    exact h1
  refine ⟨by rw [hS₂b, hagr, ← Matrix.mul_assoc, hQout, ← hS₂a], fun j' a hj' ha => ?_⟩
  rw [hE₃]
  by_cases hspan : pos ≤ j' ∧ j' < pos + (k.output ρ.words).length
  · -- a sort port of the output of the role: its reader establishes the fixed position
    obtain ⟨o, rfl⟩ : ∃ o, j' = pos + o := ⟨j' - pos, by omega⟩
    have ho : o < (k.output ρ.words).length := by omega
    have hwo : (k.output ρ.words)[o]? = some a := by
      rw [← hj']
      exact (splice_getElem?_mid w (k.output ρ.words) pos k.input.length ho (by omega)).symm
    obtain ⟨m, hm, hmpos⟩ := mem_shifted_of_sortC (W := W) (k.output ρ.words) pos o hwo ha
    have hnd := portReaders_nodup (W := W) (k.output ρ.words) pos
    have hget : ((setReads Lout rs₂ (t + tagCount e₁)).getD (pos + o) (false, 0)).2 = t + tagCount e₁ + m := by
      rw [← hmpos, setReads_getD_mem (false, 0) Lout rs₂ (t + tagCount e₁) hnd m hm (by rw [hmpos, hlen₂]; omega)]
    have habs := (hS₂d Pg hBg hnd m hm).1
    rw [hmpos] at habs
    have htag : t + tagCount (Expr.comp e₁ X) + m = t + tagCount e₁ + m := by
      show t + (tagCount e₁ + tagCount X) + m = _
      rw [htX, add_zero]
    rw [htag] at habs
    simp only [refProj, hget]
    rw [← Matrix.mul_assoc, habs]
  · -- a position away from the group: it keeps its reference and its fixed projector
    have hout' : j' < pos ∨ pos + (k.output ρ.words).length ≤ j' := by omega
    obtain ⟨j, hjm⟩ := exists_moved pos k.input.length (k.output ρ.words).length j' hout'
    have hjo : j < pos ∨ pos + k.input.length ≤ j := by
      rcases hjm with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hwj : w[j]? = some a := by
      rw [← hj']
      exact (splice_getElem?_moved w (k.output ρ.words) pos k.input.length hposw hjm).symm
    have hLin_ne : ∀ ℓ ∈ Lin, ℓ.pos ≠ j := fun ℓ hℓ => by
      have := shifted_pos (W := W) k.input pos ℓ hℓ
      omega
    have hLout_ne : ∀ ℓ ∈ Lout, ℓ.pos ≠ j' := fun ℓ hℓ => by
      have := shifted_pos (W := W) (k.output ρ.words) pos ℓ hℓ
      omega
    have hr₃ : (setReads Lout rs₂ (t + tagCount e₁)).getD j' (false, 0) = rs.getD j (false, 0) := by
      rw [setReads_getD_of_not_mem (false, 0) Lout rs₂ _ j' hLout_ne, hrs₂,
        splice_getD_moved rs₁ _ pos k.input.length (by rw [hlen₁]; exact hposw)
          (by rw [stdConfig_out_length]; exact hjm) (false, 0),
        hrs₁def, setReads_getD_of_not_mem (false, 0) Lin rs _ j hLin_ne]
    have h2 : liftPos Λ (w₂.map ρ.letter) (PosFam.single j' (projAt Pg (rs.getD j (false, 0)).2)) * S₂ =
        S₂ * liftPos Λ (w₂.map ρ.letter) (PosFam.single j' (projAt Pg (rs.getD j (false, 0)).2)) :=
      hS₂c _ fun ℓ hℓ => by simp [PosFam.single, hLout_ne ℓ hℓ]
    have h3 : liftPos Λ (w₂.map ρ.letter) (PosFam.single j' (projAt Pg (rs.getD j (false, 0)).2)) * XB =
        XB * liftPos Λ (w.map ρ.letter) (PosFam.single j (projAt Pg (rs.getD j (false, 0)).2)) :=
      role_layer_comm_single ρ f k (w.take pos) (w.drop (pos + (LayerOp.role (N := N) k).input.length))
        (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl (i + couponCount e₁)
        (t + tagCount e₁) j j' _ (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hjm)
    have h4 : liftPos Λ (w.map ρ.letter) (PosFam.single j (projAt Pg (rs.getD j (false, 0)).2)) * S₁ =
        S₁ * liftPos Λ (w.map ρ.letter) (PosFam.single j (projAt Pg (rs.getD j (false, 0)).2)) :=
      hS₁c _ fun ℓ hℓ => by simp [PosFam.single, hLin_ne ℓ hℓ]
    have h5 : liftPos Λ (w.map ρ.letter) (PosFam.single j (projAt Pg (rs.getD j (false, 0)).2)) * E = E :=
      hfix j a hwj ha hjo
    simp only [refProj, hr₃]
    rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← Matrix.mul_assoc _ XB, h3, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ S₁, h4, Matrix.mul_assoc, h5]

/-! ## Plain groups -/

/-- **A plain group keeps the normal state**: the prefix absorbs the grade projector of its sort input, and the role
carries it to its sort output. -/
theorem plain_stepN {B B' : Blocks (T := T) Λ dim} (pos : ℕ) (k : CompiledRole N W) (hkp : isPlain k = true)
    (hk : HPlainP ρ Pg B B' k) (hc : PlainComm ρ Pg B k)
    (w₀ : List (CompiledLetter N)) (rest : List (Layer N W)) (w : List (CompiledLetter N))
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
    (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)) (i t : ℕ)
    (rs : List TagRef)
    (h : (Group.layers ρ.words (.plain pos k) ++ rest).foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩)
    (hf : HfR ρ f d (Group.layers ρ.words (.plain pos k) ++ rest) e i t rs) (hlen : rs.length = w.length)
    (hN : NormalQ ρ Pg f B B' e i t rs) :
    ∃ (w₂ : List (CompiledLetter N)) (e₂ : Expr T.signature (w₀.map ρ.letter) (w₂.map ρ.letter))
      (rs₂ : List TagRef), rest.foldl (buildStep ρ w₀) (some ⟨w₂, e₂⟩) = some ⟨w', e'⟩ ∧
        HfR ρ f d rest e₂ i t rs₂ ∧ rs₂.length = w₂.length ∧ NormalQ ρ Pg f B B' e₂ i t rs₂ := by
  classical
  obtain ⟨hag, hfix⟩ := hN
  obtain ⟨wr, hfj⟩ := hf
  change (⟨pos, .role k⟩ :: rest).foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ at h
  change ∀ j, f (i + couponCount e + j) =
    (layerRefsS ρ (stdConfig ρ.words) (⟨pos, .role k⟩ :: rest) wr rs (t + tagCount e)).getD j d at hfj
  have hfit : (⟨pos, .role k⟩ : Layer N W).Fits w := fits_of_foldl ρ w₀ _ _ w e h
  have hposw : pos + k.input.length ≤ w.length := hfit.1
  simp only [List.foldl_cons, buildStep, hfit, ↓reduceDIte] at h
  set w₂ := Layer.apply ρ.words ⟨pos, .role k⟩ w with hw₂
  set X := castExpr (v' := w₂.map ρ.letter)
    (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
    (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role (N := N) k).input.length)) (.role k)) with hX
  have hlenw₂ : w₂.length = w.length - k.input.length + (k.output ρ.words).length :=
    splice_length w (k.output ρ.words) pos k.input.length hposw
  have hcX : couponCount X = 1 := (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.role k))
  have htX : tagCount X = 0 := (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.role k))
  have href : f (i + couponCount e) =
      (stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e) := by
    have := hfj 0
    rw [add_zero] at this
    rw [this]
    simp [layerRefsS]
  obtain ⟨hin, hout⟩ := plain_refs ρ k hkp (inRefs pos k.input.length rs) (t + tagCount e)
  have hR := role_layerP ρ f (B := B) (B' := B') k (w.take pos)
    (w.drop (pos + (LayerOp.role (N := N) k).input.length))
    (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl (i + couponCount e)
    (t + tagCount e) 1
    (portProj Pg (portReaders (W := W) k.input)
      (fun _ => ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e)).1.2))
    (fun p q h0 hl => by rw [href, posOp_one, Matrix.one_mul]; exact hk _ _ p q h0 hl)
  rw [take_length_of_fits ρ hfit, emb_one, liftPos_one, Matrix.one_mul,
    emb_portProj Pg pos _ _ _ (portReaders_lt _)] at hR
  have hC := role_layer_comm_emb ρ f (B := B) k (w.take pos) (w.drop (pos + (LayerOp.role (N := N) k).input.length))
    (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl (i + couponCount e)
    (t + tagCount e)
    (portProj Pg (portReaders (W := W) (k.output ρ.words))
      (fun _ => ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e)).1.2))
    (portProj Pg (portReaders (W := W) k.input)
      (fun _ => ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e)).1.2))
    (fun p q h0 hl => by rw [href]; exact hc _ _ p q h0 hl)
  rw [take_length_of_fits ρ hfit, emb_portProj Pg pos _ _ _ (portReaders_lt _),
    emb_portProj Pg pos _ _ _ (portReaders_lt _)] at hC
  set τ := ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e)).1.2 with hτ
  set Lin := (portReaders (W := W) k.input).map fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W) with hLin
  set Lout := (portReaders (W := W) (k.output ρ.words)).map fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W) with hLout
  set XB := lvalB B (decorate f X (i + couponCount e) (t + tagCount e)) with hXB
  set E := lvalB B (decorate f e i t) with hE
  have hR' : lvalB B' (decorate f X (i + couponCount e) (t + tagCount e)) =
      XB * liftPos Λ (w.map ρ.letter) (portProj Pg Lin (fun _ => τ)) := hR
  have hC' : liftPos Λ (w₂.map ρ.letter) (portProj Pg Lout (fun _ => τ)) * XB =
      XB * liftPos Λ (w.map ρ.letter) (portProj Pg Lin (fun _ => τ)) := hC
  -- the grade projector of the sort input is absorbed by the prefix
  have hinA : liftPos Λ (w.map ρ.letter) (portProj Pg Lin (fun _ => τ)) * E = E := by
    refine portProj_absorb_left Pg E Lin _ fun m hm => ?_
    have hm' : m < (sortPorts k.input).length := by rw [hLin, portReaders_length] at hm; exact hm
    have hpmem : (sortPorts k.input)[m]'hm' ∈ sortPorts k.input := List.getElem_mem hm'
    obtain ⟨hpw, hps⟩ := sortPorts_mem hpmem
    have hplt : ((sortPorts k.input)[m]'hm').1 < k.input.length := (List.getElem?_eq_some_iff.1 hpw).1
    rw [shifted_getElem_pos k.input pos m hm]
    have hwj : w[pos + ((sortPorts k.input)[m]'hm').1]? = some ((sortPorts k.input)[m]'hm').2 :=
      (getElem?_of_fits ⟨pos, .role k⟩ w hfit hplt).trans hpw
    have hτj : (rs.getD (pos + ((sortPorts k.input)[m]'hm').1) (false, 0)).2 = τ := by
      rw [hτ, hin _ hpmem]
      simp only [inRefs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hplt, List.getElem?_drop]
    have := hfix _ _ hwj hps
    simp only [refProj, hτj] at this
    exact this
  have houtA : liftPos Λ (w₂.map ρ.letter) (portProj Pg Lout (fun _ => τ)) * (XB * E) = XB * E := by
    rw [← Matrix.mul_assoc, hC', Matrix.mul_assoc, hinA]
  set rs₂ := rs.take pos ++ (stdConfig ρ.words).out k (inRefs pos k.input.length rs) (t + tagCount e) ++
    rs.drop (pos + k.input.length) with hrs₂
  have hlen₂ : rs₂.length = w₂.length := by
    rw [hrs₂, splice_length _ _ _ _ (by rw [hlen]; exact hposw), stdConfig_out_length, hlen, hlenw₂]
  refine ⟨w₂, Expr.comp e X, rs₂, h, ⟨Layer.apply ρ.words ⟨pos, .role k⟩ wr, fun j => ?_⟩, hlen₂, ?_, ?_⟩
  · have h1 := hfj (j + 1)
    simp only [layerRefsS, List.getD_cons_succ] at h1
    have e1 : i + couponCount (Expr.comp e X) + j = i + couponCount e + (j + 1) := by
      show i + (couponCount e + couponCount X) + j = _
      rw [hcX]; ring
    have e2 : t + tagCount (Expr.comp e X) = t + tagCount e := by
      show t + (tagCount e + tagCount X) = _
      rw [htX, add_zero]
    rw [e1, e2]
    exact h1
  · show lvalB B' (decorate f X (i + couponCount e) (t + tagCount e)) * lvalB B' (decorate f e i t) = XB * E
    rw [hR', hag, Matrix.mul_assoc, hinA]
  intro j' a hj' ha
  show liftPos Λ (w₂.map ρ.letter) (refProj Pg rs₂ j') * (XB * E) = XB * E
  by_cases hspan : pos ≤ j' ∧ j' < pos + (k.output ρ.words).length
  · -- the sort output: the role carries the grade projector of its sort input
    obtain ⟨o, rfl⟩ : ∃ o, j' = pos + o := ⟨j' - pos, by omega⟩
    have ho : o < (k.output ρ.words).length := by omega
    have hwo : (k.output ρ.words)[o]? = some a := by
      rw [← hj']
      exact (splice_getElem?_mid w (k.output ρ.words) pos k.input.length ho (by omega)).symm
    have hpm : (o, a) ∈ sortPorts (k.output ρ.words) := mem_sortPorts_of_sortC hwo ha
    have hτo : (rs₂.getD (pos + o) (false, 0)).2 = τ := by
      rw [hrs₂, List.getD_eq_getElem?_getD,
        splice_getElem?_mid _ _ _ _ (by rw [stdConfig_out_length]; exact ho) (by rw [hlen]; omega),
        ← List.getD_eq_getElem?_getD, hout (o, a) hpm]
    obtain ⟨m, hm, hmpos⟩ := mem_shifted_of_sortC (W := W) (k.output ρ.words) pos o hwo ha
    have hmem : pos + o ∈ Lout.map Layer.pos := List.mem_map.2 ⟨_, List.getElem_mem hm, hmpos⟩
    have hone : portProj Pg Lout (fun _ => τ) = PosFam.single (pos + o) (projAt Pg τ) :=
      portProj_const_of_le_one Pg τ Lout (by rw [hLout, portReaders_length]; exact plain_out_ports ρ k hkp) _ hmem
    simp only [refProj, hτo]
    rw [← hone]
    exact houtA
  · -- a position away from the role keeps its reference and its fixed projector
    have hout' : j' < pos ∨ pos + (k.output ρ.words).length ≤ j' := by omega
    obtain ⟨j, hjm⟩ := exists_moved pos k.input.length (k.output ρ.words).length j' hout'
    have hjo : j < pos ∨ pos + k.input.length ≤ j := by
      rcases hjm with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hwj : w[j]? = some a := by
      rw [← hj']
      exact (splice_getElem?_moved w (k.output ρ.words) pos k.input.length hposw hjm).symm
    have hrj : rs₂.getD j' (false, 0) = rs.getD j (false, 0) :=
      splice_getD_moved rs _ pos k.input.length (by rw [hlen]; exact hposw)
        (by rw [stdConfig_out_length]; exact hjm) (false, 0)
    have h3 : liftPos Λ (w₂.map ρ.letter) (PosFam.single j' (projAt Pg (rs.getD j (false, 0)).2)) * XB =
        XB * liftPos Λ (w.map ρ.letter) (PosFam.single j (projAt Pg (rs.getD j (false, 0)).2)) :=
      role_layer_comm_single ρ f k (w.take pos) (w.drop (pos + (LayerOp.role (N := N) k).input.length))
        (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl (i + couponCount e)
        (t + tagCount e) j j' _ (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hjm)
    have h5 : liftPos Λ (w.map ρ.letter) (PosFam.single j (projAt Pg (rs.getD j (false, 0)).2)) * E = E :=
      hfix j a hwj ha
    simp only [refProj, hrj]
    rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc, h5]

/-! ## The carried state of the leading plain groups -/

/-- The port projection of one layer. -/
theorem portProj_singleton (Q : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ) (ℓ : Layer N W)
    (tg : ℕ → ℕ) : portProj Q [ℓ] tg = PosFam.single ℓ.pos (projAt Q (tg 0)) := by
  show PosFam.single ℓ.pos (projAt Q (tg 0)) * 1 = _
  exact mul_one _

/-- The reader of the sort output of a collected block sits after its lines. -/
theorem portReaders_block (bw : W) :
    portReaders (W := W) ((CompiledRole.block (N := N) bw).output ρ.words) =
      [⟨(ρ.words bw).length, .read .even⟩] := by
  unfold portReaders
  rw [show (CompiledRole.block (N := N) bw).output ρ.words =
    (ρ.words bw).map CompiledLetter.ofLine ++ [CompiledLetter.even] from rfl, sortPorts_lines_even]
  rfl

/-- **A plain group keeps the carried state**: a collected block carries the grade projector along the even wire, a
swap leaves it. -/
theorem plain_stepCarry {B B' : Blocks (T := T) Λ dim} (pos : ℕ) (k : CompiledRole N W) (hkp : isPlain k = true)
    (hk : HPlainP ρ Pg B B' k) (hc : PlainComm ρ Pg B k)
    (w₀ : List (CompiledLetter N)) (rest : List (Layer N W)) (w : List (CompiledLetter N))
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
    (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)) (i t : ℕ)
    (rs : List TagRef)
    (h : (Group.layers ρ.words (.plain pos k) ++ rest).foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩)
    (hf : HfR ρ f d (Group.layers ρ.words (.plain pos k) ++ rest) e i t rs) (hlen : rs.length = w.length)
    (hP : CarryQ ρ Pg f B B' e i t rs) :
    ∃ (w₂ : List (CompiledLetter N)) (e₂ : Expr T.signature (w₀.map ρ.letter) (w₂.map ρ.letter))
      (rs₂ : List TagRef), rest.foldl (buildStep ρ w₀) (some ⟨w₂, e₂⟩) = some ⟨w', e'⟩ ∧
        HfR ρ f d rest e₂ i t rs₂ ∧ rs₂.length = w₂.length ∧ CarryQ ρ Pg f B B' e₂ i t rs₂ := by
  classical
  obtain ⟨pA, hA, huniq, htag, hagr⟩ := hP
  obtain ⟨wr, hfj⟩ := hf
  change (⟨pos, .role k⟩ :: rest).foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ at h
  change ∀ j, f (i + couponCount e + j) =
    (layerRefsS ρ (stdConfig ρ.words) (⟨pos, .role k⟩ :: rest) wr rs (t + tagCount e)).getD j d at hfj
  have hfit : (⟨pos, .role k⟩ : Layer N W).Fits w := fits_of_foldl ρ w₀ _ _ w e h
  have hposw : pos + k.input.length ≤ w.length := hfit.1
  simp only [List.foldl_cons, buildStep, hfit, ↓reduceDIte] at h
  set w₂ := Layer.apply ρ.words ⟨pos, .role k⟩ w with hw₂
  set X := castExpr (v' := w₂.map ρ.letter)
    (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
    (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role (N := N) k).input.length)) (.role k)) with hX
  have hcX : couponCount X = 1 := (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.role k))
  have htX : tagCount X = 0 := (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.role k))
  have htc : t + tagCount (Expr.comp e X) = t + tagCount e := by
    show t + (tagCount e + tagCount X) = _
    rw [htX, add_zero]
  have href : f (i + couponCount e) =
      (stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e) := by
    have := hfj 0
    rw [add_zero] at this
    rw [this]
    simp [layerRefsS]
  obtain ⟨hin, hout⟩ := plain_refs ρ k hkp (inRefs pos k.input.length rs) (t + tagCount e)
  have hR := role_layerP ρ f (B := B) (B' := B') k (w.take pos)
    (w.drop (pos + (LayerOp.role (N := N) k).input.length))
    (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl (i + couponCount e)
    (t + tagCount e) 1
    (portProj Pg (portReaders (W := W) k.input)
      (fun _ => ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e)).1.2))
    (fun p q h0 hl => by rw [href, posOp_one, Matrix.one_mul]; exact hk _ _ p q h0 hl)
  rw [take_length_of_fits ρ hfit, emb_one, liftPos_one, Matrix.one_mul,
    emb_portProj Pg pos _ _ _ (portReaders_lt _)] at hR
  have hC := role_layer_comm_emb ρ f (B := B) k (w.take pos) (w.drop (pos + (LayerOp.role (N := N) k).input.length))
    (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl (i + couponCount e)
    (t + tagCount e)
    (portProj Pg (portReaders (W := W) (k.output ρ.words))
      (fun _ => ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e)).1.2))
    (portProj Pg (portReaders (W := W) k.input)
      (fun _ => ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e)).1.2))
    (fun p q h0 hl => by rw [href]; exact hc _ _ p q h0 hl)
  rw [take_length_of_fits ρ hfit, emb_portProj Pg pos _ _ _ (portReaders_lt _),
    emb_portProj Pg pos _ _ _ (portReaders_lt _)] at hC
  set τ := ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) (t + tagCount e)).1.2 with hτ
  set Lin := (portReaders (W := W) k.input).map fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W) with hLin
  set Lout := (portReaders (W := W) (k.output ρ.words)).map fun ℓ => (⟨pos + ℓ.pos, ℓ.op⟩ : Layer N W) with hLout
  set XB := lvalB B (decorate f X (i + couponCount e) (t + tagCount e)) with hXB
  set E := lvalB B (decorate f e i t) with hE
  have hC' : liftPos Λ (w₂.map ρ.letter) (portProj Pg Lout (fun _ => τ)) * XB =
      XB * liftPos Λ (w.map ρ.letter) (portProj Pg Lin (fun _ => τ)) := hC
  have hag₂ : lvalB B' (decorate f (Expr.comp e X) i t) =
      XB * liftPos Λ (w.map ρ.letter) (portProj Pg Lin (fun _ => τ)) * lvalB B' (decorate f e i t) := by
    show lvalB B' (decorate f X (i + couponCount e) (t + tagCount e)) * lvalB B' (decorate f e i t) = _
    rw [show lvalB B' (decorate f X (i + couponCount e) (t + tagCount e)) =
      XB * liftPos Λ (w.map ρ.letter) (portProj Pg Lin (fun _ => τ)) from hR]
  set rs₂ := rs.take pos ++ (stdConfig ρ.words).out k (inRefs pos k.input.length rs) (t + tagCount e) ++
    rs.drop (pos + k.input.length) with hrs₂
  have hlenw₂ : w₂.length = w.length - k.input.length + (k.output ρ.words).length :=
    splice_length w (k.output ρ.words) pos k.input.length hposw
  have hlen₂ : rs₂.length = w₂.length := by
    rw [hrs₂, splice_length _ _ _ _ (by rw [hlen]; exact hposw), stdConfig_out_length, hlen, hlenw₂]
  refine ⟨w₂, Expr.comp e X, rs₂, h, ⟨Layer.apply ρ.words ⟨pos, .role k⟩ wr, fun j => ?_⟩, hlen₂, ?_⟩
  · have h1 := hfj (j + 1)
    simp only [layerRefsS, List.getD_cons_succ] at h1
    have e1 : i + couponCount (Expr.comp e X) + j = i + couponCount e + (j + 1) := by
      show i + (couponCount e + couponCount X) + j = _
      rw [hcX]; ring
    rw [e1, htc]
    exact h1
  rcases plain_cases k hkp with ⟨ℓ, ℓ', rfl⟩ | ⟨bw, rfl⟩
  · -- a swap leaves the even letter and its projector
    have hLin0 : portProj Pg Lin (fun _ => τ) = 1 := by
      rw [show Lin = [] by simp [hLin, portReaders, sortPorts, CompiledRole.input]]
      rfl
    have hpA : pA < pos ∨ pos + 2 ≤ pA := by
      rcases Nat.lt_or_ge pA pos with h1 | h1
      · exact Or.inl h1
      rcases Nat.lt_or_ge pA (pos + 2) with h2 | h2
      · exfalso
        obtain ⟨m, hm, rfl⟩ : ∃ m, m < 2 ∧ pA = pos + m := ⟨pA - pos, by omega, by omega⟩
        have := getElem?_of_fits ⟨pos, .role (.swap ℓ ℓ')⟩ w hfit (m := m)
          (by simpa [LayerOp.input, CompiledRole.input] using hm)
        rw [hA] at this
        interval_cases m <;> simp [LayerOp.input, CompiledRole.input] at this
      · exact Or.inr h2
    have hmv : Moved pos 2 2 pA pA := by
      rcases hpA with h1 | h1
      · exact Or.inl ⟨h1, rfl⟩
      · exact Or.inr ⟨h1, rfl⟩
    refine ⟨pA, ?_, fun j' a hj' ha => ?_, ?_, ?_⟩
    · rw [← hA]
      exact splice_getElem?_moved w _ pos _ hposw hmv
    · by_cases hspan : pos ≤ j' ∧ j' < pos + 2
      · exfalso
        obtain ⟨o, ho, rfl⟩ : ∃ o, o < 2 ∧ j' = pos + o := ⟨j' - pos, by omega, by omega⟩
        have hwo : ((CompiledRole.swap (W := W) ℓ ℓ').output ρ.words)[o]? = some a := by
          rw [← hj']
          exact (splice_getElem?_mid w _ pos _ (by simpa [CompiledRole.output] using ho) (by omega)).symm
        interval_cases o <;> simp [CompiledRole.output] at hwo <;> subst hwo <;> simp [sortC] at ha
      · obtain ⟨j, hjm⟩ := exists_moved pos (CompiledRole.swap (W := W) ℓ ℓ').input.length
          ((CompiledRole.swap (W := W) ℓ ℓ').output ρ.words).length j'
          (by simp only [CompiledRole.output, List.length_cons, List.length_nil]; omega)
        have hwj : w[j]? = some a := by
          rw [← hj']
          exact (splice_getElem?_moved w _ pos _ hposw hjm).symm
        have := huniq j a hwj ha
        simp only [Moved, CompiledRole.input, CompiledRole.output, List.length_cons, List.length_nil] at hjm
        omega
    · have hrA : rs₂.getD pA (false, 0) = rs.getD pA (false, 0) :=
        splice_getD_moved rs _ pos _ (by rw [hlen]; exact hposw) (by rw [stdConfig_out_length]; exact hmv) (false, 0)
      rw [htc, ← htag, hrA]
    · obtain ⟨n, hagr⟩ := hagr
      refine ⟨n, ?_⟩
      have h3 : liftPos Λ (w₂.map ρ.letter) (PosFam.single pA (projAt Pg (t + tagCount e) ^ n)) * XB =
          XB * liftPos Λ (w.map ρ.letter) (PosFam.single pA (projAt Pg (t + tagCount e) ^ n)) :=
        role_layer_comm_single ρ f (CompiledRole.swap ℓ ℓ') (w.take pos)
          (w.drop (pos + (LayerOp.role (N := N) (CompiledRole.swap (W := W) ℓ ℓ')).input.length))
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role (.swap ℓ ℓ')⟩ w hfit)) rfl
          (i + couponCount e) (t + tagCount e) pA pA _
          (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hmv)
      rw [hag₂, hLin0, liftPos_one, Matrix.mul_one, htc, hagr, ← Matrix.mul_assoc, ← h3, Matrix.mul_assoc]
      rfl
  · -- a collected block carries the projector along the even wire
    have hw0 : w[pos]? = some CompiledLetter.even := by
      have := getElem?_of_fits ⟨pos, .role (.block bw)⟩ w hfit (m := 0) (by simp [LayerOp.input, CompiledRole.input])
      simpa [LayerOp.input, CompiledRole.input] using this
    have hpA : pos = pA := huniq _ _ hw0 rfl
    subst hpA
    have hτ0 : τ = t + tagCount e := by
      rw [hτ, hin (0, .even) (by simp [sortPorts, CompiledRole.input]), ← htag]
      simp [inRefs, List.getD_eq_getElem?_getD, CompiledRole.input]
    have hLinB : portProj Pg Lin (fun _ => τ) = PosFam.single pos (projAt Pg τ) := by
      rw [show Lin = [⟨pos, .read .even⟩] by simp [hLin, portReaders, sortPorts, CompiledRole.input],
        portProj_singleton]
    have hLoutB : portProj Pg Lout (fun _ => τ) = PosFam.single (pos + (ρ.words bw).length) (projAt Pg τ) := by
      rw [hLout, portReaders_block ρ bw]
      exact portProj_singleton Pg _ _
    have hlo : ((CompiledRole.block (N := N) bw).output ρ.words).length = (ρ.words bw).length + 1 := by
      simp [CompiledRole.output]
    refine ⟨pos + (ρ.words bw).length, ?_, fun j' a hj' ha => ?_, ?_, ?_⟩
    · have h2 : ((CompiledRole.block (N := N) bw).output ρ.words)[(ρ.words bw).length]? = some .even := by
        simp [CompiledRole.output]
      exact (splice_getElem?_mid w ((CompiledRole.block (N := N) bw).output ρ.words) pos
        (CompiledRole.block (N := N) bw).input.length (by omega) (by omega)).trans h2
    · by_cases hspan : pos ≤ j' ∧ j' < pos + ((CompiledRole.block (N := N) bw).output ρ.words).length
      · obtain ⟨o, rfl⟩ : ∃ o, j' = pos + o := ⟨j' - pos, by omega⟩
        have hwo : ((CompiledRole.block (N := N) bw).output ρ.words)[o]? = some a := by
          rw [← hj']
          exact (splice_getElem?_mid w _ pos _ (by omega) (by omega)).symm
        have hpm := mem_sortPorts_of_sortC hwo ha
        rw [show (CompiledRole.block (N := N) bw).output ρ.words =
          (ρ.words bw).map CompiledLetter.ofLine ++ [CompiledLetter.even] from rfl, sortPorts_lines_even] at hpm
        simp only [List.mem_singleton, Prod.mk.injEq] at hpm
        rw [hpm.1]
      · exfalso
        obtain ⟨j, hjm⟩ := exists_moved pos (CompiledRole.block (N := N) bw).input.length
          ((CompiledRole.block (N := N) bw).output ρ.words).length j' (by omega)
        have hwj : w[j]? = some a := by
          rw [← hj']
          exact (splice_getElem?_moved w _ pos _ hposw hjm).symm
        have := huniq j a hwj ha
        simp only [Moved, CompiledRole.input, List.length_cons, List.length_nil] at hjm
        omega
    · have hmem : ((ρ.words bw).length, CompiledLetter.even) ∈
          sortPorts ((CompiledRole.block (N := N) bw).output ρ.words) := by
        rw [show (CompiledRole.block (N := N) bw).output ρ.words =
          (ρ.words bw).map CompiledLetter.ofLine ++ [CompiledLetter.even] from rfl, sortPorts_lines_even]
        exact List.mem_singleton_self _
      have hro : rs₂.getD (pos + (ρ.words bw).length) (false, 0) =
          ((stdConfig ρ.words).out (CompiledRole.block bw) (inRefs pos (CompiledRole.block (N := N) bw).input.length rs)
            (t + tagCount e)).getD (ρ.words bw).length (false, 0) := by
        rw [hrs₂, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          splice_getElem?_mid _ _ _ _ (by rw [stdConfig_out_length]; omega) (by rw [hlen]; omega)]
      rw [htc, ← hτ0, hτ, hro, hout _ hmem]
    · obtain ⟨n, hagr⟩ := hagr
      refine ⟨n + 1, ?_⟩
      have h1 : liftPos Λ (w₂.map ρ.letter) (PosFam.single (pos + (ρ.words bw).length) (projAt Pg τ)) * XB =
          XB * liftPos Λ (w.map ρ.letter) (PosFam.single pos (projAt Pg τ)) := by
        rw [← hLoutB, ← hLinB]
        exact hC'
      rw [hag₂, hagr, hLinB, htc, ← hτ0, ← Matrix.mul_assoc, Matrix.mul_assoc XB, liftPos_mul, single_mul_single,
        ← pow_succ', ← liftPos_single_pow_comm XB pos (pos + (ρ.words bw).length) _ h1 (n + 1), Matrix.mul_assoc]
      rfl

/-- **The first guarded group ends the carried state**: its first input reader reads the even letter at the tag it
carries and absorbs the grade projector there. -/
theorem guarded_stepCarry {B B' : Blocks (T := T) Λ dim} (pos : ℕ) (k : CompiledRole N W)
    (hkg : isGuardedRole k = true) (hB : ReaderAbsorbs (roleProj P Pg k) B) (hBg : ReaderAbsorbs Pg B)
    (hRB : ∀ (x : Fin T.letters) (t : ℕ), B' (Fin.natAdd T.signature.coupons x, readerRefs t) =
      B (Fin.natAdd T.signature.coupons x, readerRefs t))
    (hk : HRoleP ρ (roleProj P Pg k) (stdConfig ρ.words) B B' k) (w₀ : List (CompiledLetter N))
    (rest : List (Layer N W)) (w : List (CompiledLetter N)) (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
    (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)) (i t : ℕ)
    (rs : List TagRef)
    (h : (Group.layers ρ.words (.guarded pos k) ++ rest).foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩)
    (hf : HfR ρ f d (Group.layers ρ.words (.guarded pos k) ++ rest) e i t rs) (hlen : rs.length = w.length)
    (hP : CarryQ ρ Pg f B B' e i t rs) :
    ∃ (w₂ : List (CompiledLetter N)) (e₂ : Expr T.signature (w₀.map ρ.letter) (w₂.map ρ.letter))
      (rs₂ : List TagRef), rest.foldl (buildStep ρ w₀) (some ⟨w₂, e₂⟩) = some ⟨w', e'⟩ ∧
        HfR ρ f d rest e₂ i t rs₂ ∧ rs₂.length = w₂.length ∧ NormalQ ρ Pg f B B' e₂ i t rs₂ := by
  obtain ⟨pA, -, huniq, -, n, hagr⟩ := hP
  obtain ⟨p, ps, hps⟩ := guarded_sortPorts k hkg
  have hpmem : p ∈ sortPorts k.input := by rw [hps]; exact List.mem_cons_self
  obtain ⟨hpw, hps'⟩ := sortPorts_mem hpmem
  have hp1 : p.1 < k.input.length := (List.getElem?_eq_some_iff.1 hpw).1
  have hfirst : (⟨pos + p.1, .read p.2⟩ : Layer N W).Fits w := by
    have h' := h
    simp only [Group.layers, hps, List.map_cons, List.cons_append, List.append_assoc] at h'
    exact fits_of_foldl ρ w₀ _ _ w e h'
  have hwp : w[pos + p.1]? = some p.2 := by
    have := getElem?_of_fits ⟨pos + p.1, .read p.2⟩ w hfirst (m := 0) (by simp [LayerOp.input])
    simpa [LayerOp.input] using this
  have hpA : pos + p.1 = pA := huniq _ _ hwp hps'
  have hfixv : ∀ j a, w[j]? = some a → sortC a = true → (j < pos ∨ pos + k.input.length ≤ j) →
      liftPos Λ (w.map ρ.letter) (refProj Pg rs j) * lvalB B (decorate f e i t) = lvalB B (decorate f e i t) := by
    intro j a hj ha hjo
    have := huniq j a hj ha
    omega
  have hlen0 : 0 < (sortPorts k.input).length := by rw [hps]; simp
  refine guarded_stepQ ρ P Pg f d pos k hB hBg hRB hk w₀ rest w e w' e' i t rs h hf hlen _
    (Or.inr ⟨0, hlen0, n, ?_⟩) hagr hfixv
  have h0 : (sortPorts k.input)[0]'hlen0 = p := by simp [hps]
  rw [h0, hpA, add_zero]

/-! ## The fold -/

/-- The hypotheses on the role of a group: a guarded role is its role between the projectors it is read between, a
plain role is its role after the grade projector of its sort input and commutes with the grade projector of its sort
wire. -/
def GroupOKQ (B B' : Blocks (T := T) Λ dim) : Group N W → Prop
  | .guarded _ k => isGuardedRole k = true ∧ HRoleP ρ (roleProj P Pg k) (stdConfig ρ.words) B B' k
  | .plain _ k => isPlain k = true ∧ HPlainP ρ Pg B B' k ∧ PlainComm ρ Pg B k

/-- **The groups keep the normal state.** -/
theorem groups_stepN {B B' : Blocks (T := T) Λ dim} (hB : ReaderAbsorbs P B) (hBg : ReaderAbsorbs Pg B)
    (hRB : ∀ (x : Fin T.letters) (t : ℕ), B' (Fin.natAdd T.signature.coupons x, readerRefs t) =
      B (Fin.natAdd T.signature.coupons x, readerRefs t))
    (w₀ : List (CompiledLetter N)) :
    ∀ (groups : List (Group N W)), (∀ g ∈ groups, GroupOKQ ρ P Pg B B' g) →
      ∀ (rest : List (Layer N W)) (w : List (CompiledLetter N))
        (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
        (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)) (i t : ℕ)
        (rs : List TagRef),
      (groups.flatMap (Group.layers ρ.words) ++ rest).foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      HfR ρ f d (groups.flatMap (Group.layers ρ.words) ++ rest) e i t rs → rs.length = w.length →
      NormalQ ρ Pg f B B' e i t rs →
      ∃ (w₂ : List (CompiledLetter N)) (e₂ : Expr T.signature (w₀.map ρ.letter) (w₂.map ρ.letter))
        (rs₂ : List TagRef), rest.foldl (buildStep ρ w₀) (some ⟨w₂, e₂⟩) = some ⟨w', e'⟩ ∧
          HfR ρ f d rest e₂ i t rs₂ ∧ rs₂.length = w₂.length ∧ NormalQ ρ Pg f B B' e₂ i t rs₂
  | [], _, rest, w, e, w', e', i, t, rs, h, hf, hlen, hN => ⟨w, e, rs, h, hf, hlen, hN⟩
  | g :: gs, hgs, rest, w, e, w', e', i, t, rs, h, hf, hlen, hN => by
    rw [List.flatMap_cons, List.append_assoc] at h hf
    obtain ⟨w₁, e₁, rs₁, h₁, hf₁, hlen₁, hN₁⟩ : ∃ (w₁ : List (CompiledLetter N))
        (e₁ : Expr T.signature (w₀.map ρ.letter) (w₁.map ρ.letter)) (rs₁ : List TagRef),
        (gs.flatMap (Group.layers ρ.words) ++ rest).foldl (buildStep ρ w₀) (some ⟨w₁, e₁⟩) = some ⟨w', e'⟩ ∧
          HfR ρ f d (gs.flatMap (Group.layers ρ.words) ++ rest) e₁ i t rs₁ ∧ rs₁.length = w₁.length ∧
          NormalQ ρ Pg f B B' e₁ i t rs₁ := by
      obtain ⟨hag, hfx⟩ := hN
      cases g with
      | guarded pos k =>
        obtain ⟨-, hk⟩ := hgs (.guarded pos k) List.mem_cons_self
        exact guarded_stepQ ρ P Pg f d pos k (roleProj_rec P Pg (Q := fun P' => ReaderAbsorbs P' B) hB hBg k) hBg
          hRB hk w₀ _ w e w' e' i t rs h hf hlen 1 (Or.inl rfl) (by rw [liftPos_one, Matrix.one_mul]; exact hag)
          (fun j a hj ha _ => hfx j a hj ha)
      | plain pos k =>
        obtain ⟨hkp, hk, hc⟩ := hgs (.plain pos k) List.mem_cons_self
        exact plain_stepN ρ Pg f d pos k hkp hk hc w₀ _ w e w' e' i t rs h hf hlen ⟨hag, hfx⟩
    exact groups_stepN hB hBg hRB w₀ gs (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) rest w₁ e₁ w' e' i t
      rs₁ h₁ hf₁ hlen₁ hN₁

/-- **The groups end the carried state at the first guarded group**: after the groups the state is normal, or carried
when all the groups are plain. -/
theorem groups_stepCarry {B B' : Blocks (T := T) Λ dim} (hB : ReaderAbsorbs P B) (hBg : ReaderAbsorbs Pg B)
    (hRB : ∀ (x : Fin T.letters) (t : ℕ), B' (Fin.natAdd T.signature.coupons x, readerRefs t) =
      B (Fin.natAdd T.signature.coupons x, readerRefs t))
    (w₀ : List (CompiledLetter N)) :
    ∀ (groups : List (Group N W)), (∀ g ∈ groups, GroupOKQ ρ P Pg B B' g) →
      ∀ (rest : List (Layer N W)) (w : List (CompiledLetter N))
        (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
        (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)) (i t : ℕ)
        (rs : List TagRef),
      (groups.flatMap (Group.layers ρ.words) ++ rest).foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      HfR ρ f d (groups.flatMap (Group.layers ρ.words) ++ rest) e i t rs → rs.length = w.length →
      CarryQ ρ Pg f B B' e i t rs →
      ∃ (w₂ : List (CompiledLetter N)) (e₂ : Expr T.signature (w₀.map ρ.letter) (w₂.map ρ.letter))
        (rs₂ : List TagRef), rest.foldl (buildStep ρ w₀) (some ⟨w₂, e₂⟩) = some ⟨w', e'⟩ ∧
          HfR ρ f d rest e₂ i t rs₂ ∧ rs₂.length = w₂.length ∧
          (NormalQ ρ Pg f B B' e₂ i t rs₂ ∨
            (CarryQ ρ Pg f B B' e₂ i t rs₂ ∧ ∀ g ∈ groups, ∃ pos k, g = .plain pos k))
  | [], _, rest, w, e, w', e', i, t, rs, h, hf, hlen, hP =>
    ⟨w, e, rs, h, hf, hlen, Or.inr ⟨hP, fun g hg => absurd hg List.not_mem_nil⟩⟩
  | g :: gs, hgs, rest, w, e, w', e', i, t, rs, h, hf, hlen, hP => by
    rw [List.flatMap_cons, List.append_assoc] at h hf
    cases g with
    | guarded pos k =>
      obtain ⟨hkg, hk⟩ := hgs (.guarded pos k) List.mem_cons_self
      obtain ⟨w₁, e₁, rs₁, h₁, hf₁, hlen₁, hN₁⟩ := guarded_stepCarry ρ P Pg f d pos k hkg
        (roleProj_rec P Pg (Q := fun P' => ReaderAbsorbs P' B) hB hBg k) hBg hRB hk w₀ _ w e w' e' i t rs h hf hlen
        hP
      obtain ⟨w₂, e₂, rs₂, h₂, hf₂, hlen₂, hN₂⟩ := groups_stepN ρ P Pg f d hB hBg hRB w₀ gs
        (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) rest w₁ e₁ w' e' i t rs₁ h₁ hf₁ hlen₁ hN₁
      exact ⟨w₂, e₂, rs₂, h₂, hf₂, hlen₂, Or.inl hN₂⟩
    | plain pos k =>
      obtain ⟨hkp, hk, hc⟩ := hgs (.plain pos k) List.mem_cons_self
      obtain ⟨w₁, e₁, rs₁, h₁, hf₁, hlen₁, hP₁⟩ := plain_stepCarry ρ Pg f d pos k hkp hk hc w₀ _ w e w' e' i t
        rs h hf hlen hP
      obtain ⟨w₂, e₂, rs₂, h₂, hf₂, hlen₂, hS⟩ := groups_stepCarry hB hBg hRB w₀ gs
        (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) rest w₁ e₁ w' e' i t rs₁ h₁ hf₁ hlen₁ hP₁
      refine ⟨w₂, e₂, rs₂, h₂, hf₂, hlen₂, ?_⟩
      rcases hS with hS | ⟨hS, hpl⟩
      · exact Or.inl hS
      · refine Or.inr ⟨hS, fun g' hg' => ?_⟩
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨pos, k, rfl⟩
        · exact hpl g' hg'

/-! ## The compiled expression and its prefixes -/

/-- **The fold from the root**: after the layers of groups from the even word of the root, read in the carried state,
the configured blocks evaluate as the blocks, or the word is not empty and all the groups are plain. -/
theorem groups_from_root {B B' : Blocks (T := T) Λ dim} (hB : ReaderAbsorbs P B) (hBg : ReaderAbsorbs Pg B)
    (hRB : ∀ (x : Fin T.letters) (t : ℕ), B' (Fin.natAdd T.signature.coupons x, readerRefs t) =
      B (Fin.natAdd T.signature.coupons x, readerRefs t))
    (gs : List (Group N W)) (hgs : ∀ g ∈ gs, GroupOKQ ρ P Pg B B' g) {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] (gs.flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) (i t : ℕ) (hi : i = 1)
    (ht : t = 0) :
    lvalB B' (decorate (compiledRefs ρ (stdConfig ρ.words) gs) e i t) =
        lvalB B (decorate (compiledRefs ρ (stdConfig ρ.words) gs) e i t) ∨
      (w ≠ [] ∧ ∀ g ∈ gs, ∃ pos k, g = .plain pos k) := by
  subst hi ht
  have h₀ : (gs.flatMap (Group.layers ρ.words) ++ []).foldl (buildStep ρ [.even])
      (some ⟨[.even], Expr.id _⟩) = some ⟨w, e⟩ := by rw [List.append_nil]; exact hb
  have hf₀ : HfR ρ (compiledRefs ρ (stdConfig ρ.words) gs) (stdConfig ρ.words).root
      (gs.flatMap (Group.layers ρ.words) ++ []) (w₀ := [.even]) (w := [.even]) (Expr.id _) 1 0 [(false, 0)] := by
    refine ⟨[.even], fun i' => ?_⟩
    show compiledRefs ρ (stdConfig ρ.words) gs (1 + 0 + i') =
      (layerRefsS ρ (stdConfig ρ.words) (gs.flatMap (Group.layers ρ.words) ++ []) [.even] [(false, 0)]
        (0 + 0)).getD i' (stdConfig ρ.words).root
    rw [List.append_nil, show 1 + 0 + i' = i' + 1 by omega]
    exact List.getD_cons_succ
  have hP₀ : CarryQ ρ Pg (compiledRefs ρ (stdConfig ρ.words) gs) B B' (w₀ := [.even]) (w := [.even])
      (Expr.id _) 1 0 [(false, 0)] := by
    refine ⟨0, rfl, fun i' a hi' _ => ?_, rfl, 0, ?_⟩
    · rcases i' with _ | i'
      · rfl
      · simp at hi'
    · rw [single_pow_zero, liftPos_one, Matrix.one_mul]
      exact rfl
  obtain ⟨w₂, e₂, rs₂, h₂, -, -, hS⟩ := groups_stepCarry ρ P Pg (compiledRefs ρ (stdConfig ρ.words) gs)
    (stdConfig ρ.words).root hB hBg hRB [.even] gs hgs [] [.even] (Expr.id _) w e 1 0 [(false, 0)] h₀ hf₀ rfl
    hP₀
  simp only [List.foldl_nil, Option.some.injEq, Sigma.mk.injEq] at h₂
  obtain ⟨rfl, h₃⟩ := h₂
  rw [eq_of_heq h₃] at hS
  rcases hS with ⟨hag, -⟩ | ⟨⟨pA, hA, -⟩, hpl⟩
  · exact Or.inl hag
  · refine Or.inr ⟨fun hw => ?_, hpl⟩
    rw [hw] at hA
    exact absurd hA (by simp)

/-- **The configured blocks of the compiled expression evaluate as the blocks** when the readers absorb the
projectors of the tags and the grade projectors, every guarded role is its role between the projectors of
the readers of its group, every plain role is its role after the grade projector of its sort input and commutes with
the grade projector of its sort wire, and the readers and the root are their configured blocks. -/
theorem lvalB_plain_compiled {B B' : Blocks (T := T) Λ dim} (hB : ReaderAbsorbs P B) (hBg : ReaderAbsorbs Pg B)
    (hRB : ∀ (x : Fin T.letters) (t : ℕ), B' (Fin.natAdd T.signature.coupons x, readerRefs t) =
      B (Fin.natAdd T.signature.coupons x, readerRefs t))
    (hroot : B' (Fin.castAdd T.letters (ρ.coupon .root), (stdConfig ρ.words).root) =
      B (Fin.castAdd T.letters (ρ.coupon .root), (stdConfig ρ.words).root))
    (groups : List (Group N W)) (hgs : ∀ g ∈ groups, GroupOKQ ρ P Pg B B' g)
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) :
    lvalB B' (compiledRefExpr ρ (stdConfig ρ.words) groups) =
      lvalB B (compiledRefExpr ρ (stdConfig ρ.words) groups) := by
  obtain ⟨e', he'⟩ := foldl_buildStep_of_run ρ [.even] _ [.even] (Expr.id _) [] hfit
  have hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], e'⟩ := he'
  have hrest : compiledRest ρ groups = castExpr (ρ.output_eq .root).symm rfl e' := by
    unfold compiledRest; rw [hb]
  set f := compiledRefs ρ (stdConfig ρ.words) groups with hfdef
  have hroot1 : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have hroot0 : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  show lvalB B' (decorate f (compiledRest ρ groups) (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ))) *
      lvalB B' (decorate f (rootExpr ρ) 0 0) =
    lvalB B (decorate f (compiledRest ρ groups) (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ))) *
      lvalB B (decorate f (rootExpr ρ) 0 0)
  congr 1
  · have hc := decorate_castExpr f (ρ.output_eq .root).symm rfl e' (0 + couponCount (rootExpr ρ))
      (0 + tagCount (rootExpr ρ))
    rw [hrest, hc]
    refine castP_rec _ _ _ (fun {u v} e => lvalB B' e = lvalB B e) ?_
    rcases groups_from_root ρ P Pg hB hBg hRB groups hgs e' hb (0 + couponCount (rootExpr ρ))
      (0 + tagCount (rootExpr ρ)) (by rw [hroot1]) (by rw [hroot0]) with hag | ⟨hw, -⟩
    · exact hag
    · exact absurd rfl hw
  · show lvalB B' (decorate f (castExpr (ρ.input_eq .root) rfl (Expr.coupon (ρ.coupon .root))) 0 0) =
      lvalB B (decorate f (castExpr (ρ.input_eq .root) rfl (Expr.coupon (ρ.coupon .root))) 0 0)
    have hc := decorate_castExpr f (ρ.input_eq .root) rfl (Expr.coupon (S := T.signature) (ρ.coupon .root)) 0 0
    rw [hc]
    refine castP_rec _ _ _ (fun {u v} e => lvalB B' e = lvalB B e) ?_
    refine castP_rec _ _ _ (fun {u v} e => lvalB B' e = lvalB B e) ?_
    refine lvalB_atom_congr _ ?_
    have : f 0 = (stdConfig ρ.words).root := by rw [hfdef]; rfl
    rw [this]
    exact hroot

/-! ## The even letter of the root before the first guarded group -/

/-- **A plain role keeps a single even sort letter**: when the word has exactly one sort letter, the even letter, so
does the word after a plain role that fits it. -/
theorem plain_word_step (pos : ℕ) (k : CompiledRole N W) (hkp : isPlain k = true) (w : List (CompiledLetter N))
    (hfit : (⟨pos, .role k⟩ : Layer N W).Fits w) (pA : ℕ) (hA : w[pA]? = some CompiledLetter.even)
    (huniq : ∀ (j : ℕ) (a : CompiledLetter N), w[j]? = some a → sortC a = true → j = pA) :
    ∃ pA' : ℕ, (Layer.apply ρ.words ⟨pos, .role k⟩ w)[pA']? = some CompiledLetter.even ∧
      ∀ (j : ℕ) (a : CompiledLetter N), (Layer.apply ρ.words ⟨pos, .role k⟩ w)[j]? = some a → sortC a = true →
        j = pA' := by
  have hposw : pos + k.input.length ≤ w.length := hfit.1
  rcases plain_cases k hkp with ⟨ℓ, ℓ', rfl⟩ | ⟨bw, rfl⟩
  · have hpA : pA < pos ∨ pos + 2 ≤ pA := by
      rcases Nat.lt_or_ge pA pos with h1 | h1
      · exact Or.inl h1
      rcases Nat.lt_or_ge pA (pos + 2) with h2 | h2
      · exfalso
        obtain ⟨m, hm, rfl⟩ : ∃ m, m < 2 ∧ pA = pos + m := ⟨pA - pos, by omega, by omega⟩
        have := getElem?_of_fits ⟨pos, .role (.swap ℓ ℓ')⟩ w hfit (m := m)
          (by simpa [LayerOp.input, CompiledRole.input] using hm)
        rw [hA] at this
        interval_cases m <;> simp [LayerOp.input, CompiledRole.input] at this
      · exact Or.inr h2
    have hmv : Moved pos 2 2 pA pA := by
      rcases hpA with h1 | h1
      · exact Or.inl ⟨h1, rfl⟩
      · exact Or.inr ⟨h1, rfl⟩
    refine ⟨pA, ?_, fun j' a hj' ha => ?_⟩
    · rw [← hA]
      exact splice_getElem?_moved w _ pos _ hposw hmv
    · by_cases hspan : pos ≤ j' ∧ j' < pos + 2
      · exfalso
        obtain ⟨o, ho, rfl⟩ : ∃ o, o < 2 ∧ j' = pos + o := ⟨j' - pos, by omega, by omega⟩
        have hwo : ((CompiledRole.swap (W := W) ℓ ℓ').output ρ.words)[o]? = some a := by
          rw [← hj']
          exact (splice_getElem?_mid w _ pos _ (by simpa [CompiledRole.output] using ho) (by omega)).symm
        interval_cases o <;> simp [CompiledRole.output] at hwo <;> subst hwo <;> simp [sortC] at ha
      · obtain ⟨j, hjm⟩ := exists_moved pos (CompiledRole.swap (W := W) ℓ ℓ').input.length
          ((CompiledRole.swap (W := W) ℓ ℓ').output ρ.words).length j'
          (by simp only [CompiledRole.output, List.length_cons, List.length_nil]; omega)
        have hwj : w[j]? = some a := by
          rw [← hj']
          exact (splice_getElem?_moved w _ pos _ hposw hjm).symm
        have := huniq j a hwj ha
        simp only [Moved, CompiledRole.input, CompiledRole.output, List.length_cons, List.length_nil] at hjm
        omega
  · have hw0 : w[pos]? = some CompiledLetter.even := by
      have := getElem?_of_fits ⟨pos, .role (.block bw)⟩ w hfit (m := 0) (by simp [LayerOp.input, CompiledRole.input])
      simpa [LayerOp.input, CompiledRole.input] using this
    have hpA : pos = pA := huniq _ _ hw0 rfl
    subst hpA
    have hlo : ((CompiledRole.block (N := N) bw).output ρ.words).length = (ρ.words bw).length + 1 := by
      simp [CompiledRole.output]
    refine ⟨pos + (ρ.words bw).length, ?_, fun j' a hj' ha => ?_⟩
    · have h2 : ((CompiledRole.block (N := N) bw).output ρ.words)[(ρ.words bw).length]? = some .even := by
        simp [CompiledRole.output]
      exact (splice_getElem?_mid w ((CompiledRole.block (N := N) bw).output ρ.words) pos
        (CompiledRole.block (N := N) bw).input.length (by omega) (by omega)).trans h2
    · by_cases hspan : pos ≤ j' ∧ j' < pos + ((CompiledRole.block (N := N) bw).output ρ.words).length
      · obtain ⟨o, rfl⟩ : ∃ o, j' = pos + o := ⟨j' - pos, by omega⟩
        have hwo : ((CompiledRole.block (N := N) bw).output ρ.words)[o]? = some a := by
          rw [← hj']
          exact (splice_getElem?_mid w _ pos _ (by omega) (by omega)).symm
        have hpm := mem_sortPorts_of_sortC hwo ha
        rw [show (CompiledRole.block (N := N) bw).output ρ.words =
          (ρ.words bw).map CompiledLetter.ofLine ++ [CompiledLetter.even] from rfl, sortPorts_lines_even] at hpm
        simp only [List.mem_singleton, Prod.mk.injEq] at hpm
        rw [hpm.1]
      · exfalso
        obtain ⟨j, hjm⟩ := exists_moved pos (CompiledRole.block (N := N) bw).input.length
          ((CompiledRole.block (N := N) bw).output ρ.words).length j' (by omega)
        have hwj : w[j]? = some a := by
          rw [← hj']
          exact (splice_getElem?_moved w _ pos _ hposw hjm).symm
        have := huniq j a hwj ha
        simp only [Moved, CompiledRole.input, List.length_cons, List.length_nil] at hjm
        omega

/-- **Plain groups keep the even letter of the root**: the layers of plain groups lead from a word with exactly one
sort letter, the even letter, to a word that is not empty. -/
theorem run_plain_ne_nil : ∀ (gs : List (Group N W)) (w₀ w : List (CompiledLetter N)) (pA : ℕ),
    (∀ g ∈ gs, ∃ pos k, g = .plain pos k ∧ isPlain k = true) → w₀[pA]? = some CompiledLetter.even →
    (∀ (j : ℕ) (a : CompiledLetter N), w₀[j]? = some a → sortC a = true → j = pA) →
    runLayers ρ.words w₀ (gs.flatMap (Group.layers ρ.words)) = some w → w ≠ []
  | [], w₀, w, pA, _, hA, _, h => by
    simp only [List.flatMap_nil, runLayers, Option.some.injEq] at h
    subst h
    intro hw
    rw [hw] at hA
    exact absurd hA (by simp)
  | g :: gs, w₀, w, pA, hgs, hA, huniq, h => by
    obtain ⟨pos, k, rfl, hk⟩ := hgs g List.mem_cons_self
    simp only [List.flatMap_cons, Group.layers, List.singleton_append, runLayers] at h
    by_cases hfit : (⟨pos, .role k⟩ : Layer N W).Fits w₀
    · simp only [hfit, ↓reduceIte] at h
      obtain ⟨pA', hA', hu'⟩ := plain_word_step ρ pos k hk w₀ hfit pA hA huniq
      exact run_plain_ne_nil gs _ w pA' (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) hA' hu' h
    · simp only [hfit, ↓reduceIte] at h
      exact absurd h (by simp)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
