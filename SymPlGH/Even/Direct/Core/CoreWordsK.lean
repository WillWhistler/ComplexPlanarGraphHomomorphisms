module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.Route.RouteIslandCores

/-!
# The outer words at the reached nodes of an island core with independent leg addresses

Lemma 14.22 (the island cores, the enlarged recursion), at a respelled
state (the identity and the cap of the leg of a decoder leaf at two ports).

Along the walk of an island core with independent leg addresses (`IslandCoreCK`) whose root has the outer words of its
word subdivisions (`ProbeWords`), every reached node has them (`probeWords_coreReachedK`), so every reached word
subdivision has its source between its outer words (`stripWords_coreReachedK`): the nodes met by the walk are nodes of
the enlarged form, the tensor products around the child of a word subdivision, nodes without tables (inside a decoder
leaf, which the walk enters when its two leg ports differ) and nodes without arms (`CoreWordsAtK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

section Reached

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (closeL localL stripL leafL : ℕ → Bool)

/-- **An expression without tables has the outer words of its word subdivisions and the leg words of its leaves**: it
holds no strip coupon and no decoder leaf. -/
theorem probeWords_of_tableFree : ∀ {s : CExpr S}, CTableFree s →
    ProbeWords ws (isLocalC closeL localL) (isStripC stripL) s
  | .comp f g, h => by
      have hloc : isLocalC closeL localL f = false := by
        cases f with
        | table _ _ _ => exact h.1.elim
        | _ => rfl
      have hg : ∀ l s t, g ≠ .table l s t := fun l s t e => by rw [e] at h; exact h.2.elim
      rw [ProbeWords.eq_def]
      simp only [hloc, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i i₁ C i₂
        have hst : isStripC stripL (.comp f (.tensor i₁ (.tensor C i₂))) = false := by
          cases f with
          | table _ _ _ => exact h.1.elim
          | _ => rfl
        simp only [hst, Bool.false_eq_true, ↓reduceIte]
        exact leafTie_comp_of_not_table ws fun _ _ _ e => nomatch e
      · exact leafTie_comp_of_not_table ws hg
  | .tensor _ _, h => ⟨probeWords_of_tableFree h.1, probeWords_of_tableFree h.2⟩
  | .table _ _ _, h => h.elim
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- **The nodes met by the walk of an island core with independent leg addresses** (Lemma 14.22): a node of the
enlarged form or the core itself with the outer words of its word subdivisions, the tensor product of the outer
identities around the child of a word subdivision, or of the child and the right outer identity, a node without tables,
or a node without arms. -/
def CoreWordsAtK (s : CExpr S) : Prop :=
  (ProbeWords ws (isLocalC closeL localL) (isStripC stripL) s ∧
      (EnlargedCK localL stripL leafL s ∨ IslandCoreCK closeL localL stripL leafL s)) ∨
    (∃ w₁ C w₂, s = .tensor (.identity w₁) (.tensor C (.identity w₂)) ∧
      ProbeWords ws (isLocalC closeL localL) (isStripC stripL) C ∧ EnlargedCK localL stripL leafL C) ∨
    (∃ C w₂, s = .tensor C (.identity w₂) ∧
      ProbeWords ws (isLocalC closeL localL) (isStripC stripL) C ∧ EnlargedCK localL stripL leafL C) ∨
    CTableFree s ∨ ((∀ f g, s ≠ .comp f g) ∧ ∀ f g, s ≠ .tensor f g)

variable {ws closeL localL stripL leafL}

/-- An expression that is neither a composite nor a tensor has its core words. -/
theorem coreWordsAtK_atom {s : CExpr S} (h1 : ∀ f g, s ≠ .comp f g) (h2 : ∀ f g, s ≠ .tensor f g) :
    CoreWordsAtK ws closeL localL stripL leafL s :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))

/-- A table has its core words. -/
theorem coreWordsAtK_table (l : ℕ) (a b : ℕ × Bool) :
    CoreWordsAtK ws closeL localL stripL leafL (.table l a b : CExpr S) :=
  coreWordsAtK_atom (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-- An identity has its core words. -/
theorem coreWordsAtK_identity (w : ℕ × Bool) : CoreWordsAtK ws closeL localL stripL leafL (.identity w : CExpr S) :=
  coreWordsAtK_atom (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-- A table-free expression has its core words. -/
theorem coreWordsAtK_free {s : CExpr S} (h : CTableFree s) : CoreWordsAtK ws closeL localL stripL leafL s :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- **A node met by the walk of an island core has the outer words of its word subdivisions.** -/
theorem probeWords_of_coreWordsAtK {s : CExpr S} (h : CoreWordsAtK ws closeL localL stripL leafL s) :
    ProbeWords ws (isLocalC closeL localL) (isStripC stripL) s := by
  rcases h with ⟨h, -⟩ | ⟨w₁, C, w₂, rfl, hC, -⟩ | ⟨C, w₂, rfl, hC, -⟩ | h | ⟨h1, h2⟩
  · exact h
  · show ProbeWords ws _ _ (.identity w₁) ∧ (ProbeWords ws _ _ C ∧ ProbeWords ws _ _ (.identity w₂))
    exact ⟨trivial, hC, trivial⟩
  · show ProbeWords ws _ _ C ∧ ProbeWords ws _ _ (.identity w₂)
    exact ⟨hC, trivial⟩
  · exact probeWords_of_tableFree ws closeL localL stripL h
  · cases s with
    | comp f g => exact absurd rfl (h1 f g)
    | tensor f g => exact absurd rfl (h2 f g)
    | _ => trivial

/-- The leg side of a decoder leaf holds no table. -/
theorem cTableFree_decLeafLegs (k : Fin S.coupons) (r : ℕ) (w₀ w₁ ds ds' i e : ℕ × Bool) :
    CTableFree (.tensor (.identity w₀) (.tensor (.comp (.tensor (decoderExpr k r) (.identity ds))
      (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) (.identity w₁)) : CExpr S) := by
  simp [CTableFree, decoderExpr]

/-- The core words of a composite give those of its left factor. -/
theorem coreWordsAtK_compL {f g : CExpr S} (h : CoreWordsAtK ws closeL localL stripL leafL (.comp f g)) :
    CoreWordsAtK ws closeL localL stripL leafL f := by
  rcases h with ⟨-, hE | hI⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | h | ⟨h1, -⟩
  · cases hE with
    | node _ _ => exact coreWordsAtK_table _ _ _
    | strip _ _ => exact coreWordsAtK_table _ _ _
    | decLeaf _ => exact coreWordsAtK_free (cTableFree_decLeafLegs _ _ _ _ _ _ _ _)
  · cases f with
    | table l a b => exact coreWordsAtK_table l a b
    | _ => simp [IslandCoreCK] at hI
  · cases he
  · cases he
  · exact coreWordsAtK_free h.1
  · exact absurd rfl (h1 f g)

/-- The core words of a composite give those of its right factor, when strip labels are neither
closing nor local. -/
theorem coreWordsAtK_compR (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false) {f g : CExpr S}
    (h : CoreWordsAtK ws closeL localL stripL leafL (.comp f g)) : CoreWordsAtK ws closeL localL stripL leafL g := by
  rcases h with ⟨hp, hE | hI⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | h | ⟨h1, -⟩
  · cases hE with
    | @node l a b g hl hg =>
        rw [ProbeWords.eq_def] at hp
        simp only [isLocalC, hl, Bool.or_true, ↓reduceIte] at hp
        exact Or.inl ⟨hp, Or.inl hg⟩
    | @strip l a b w₁ w₂ C hl hC =>
        have hloc : isLocalC closeL localL (.table l a b : CExpr S) = false := by
          simp [isLocalC, (hdisj l hl).1, (hdisj l hl).2]
        have hst : isStripC stripL (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) :
            CExpr S) = true := hl
        rw [ProbeWords] at hp
        simp only [hloc, hst, Bool.false_eq_true, ↓reduceIte] at hp
        exact Or.inr (Or.inl ⟨w₁, C, w₂, rfl, hp.2, hC⟩)
    | decLeaf _ => exact coreWordsAtK_table _ _ _
  · cases f with
    | table l a b =>
        obtain ⟨hcl, hU⟩ := hI
        rw [ProbeWords.eq_def] at hp
        simp only [isLocalC, hcl, Bool.true_or, ↓reduceIte] at hp
        exact Or.inl ⟨hp, Or.inl hU⟩
    | _ => simp [IslandCoreCK] at hI
  · cases he
  · cases he
  · exact coreWordsAtK_free h.2
  · exact absurd rfl (h1 f g)

/-- The core words of a tensor give those of its left factor. -/
theorem coreWordsAtK_tensorL {f g : CExpr S} (h : CoreWordsAtK ws closeL localL stripL leafL (.tensor f g)) :
    CoreWordsAtK ws closeL localL stripL leafL f := by
  rcases h with ⟨hp, hE | hI⟩ | ⟨w₁, C, w₂, he, -⟩ | ⟨C, w₂, he, hC, hEC⟩ | h | ⟨-, h2⟩
  · cases hE with
    | tensor hf _ => exact Or.inl ⟨hp.1, Or.inl hf⟩
  · simp [IslandCoreCK] at hI
  · cases he
    exact coreWordsAtK_identity w₁
  · cases he
    exact Or.inl ⟨hC, Or.inl hEC⟩
  · exact coreWordsAtK_free h.1
  · exact absurd rfl (h2 f g)

/-- The core words of a tensor give those of its right factor. -/
theorem coreWordsAtK_tensorR {f g : CExpr S} (h : CoreWordsAtK ws closeL localL stripL leafL (.tensor f g)) :
    CoreWordsAtK ws closeL localL stripL leafL g := by
  rcases h with ⟨hp, hE | hI⟩ | ⟨w₁, C, w₂, he, hC, hEC⟩ | ⟨C, w₂, he, -⟩ | h | ⟨-, h2⟩
  · cases hE with
    | tensor _ hg => exact Or.inl ⟨hp.2, Or.inl hg⟩
  · simp [IslandCoreCK] at hI
  · cases he
    exact Or.inr (Or.inr (Or.inl ⟨C, w₂, rfl, hC, hEC⟩))
  · cases he
    exact coreWordsAtK_identity w₂
  · exact coreWordsAtK_free h.2
  · exact absurd rfl (h2 f g)

/-- **Every node reached by the walk of an island core with independent leg addresses has the outer words of its word
subdivisions** (Lemma 14.22): from a root met by the walk of the core, along the arms of its composites off the leaves
and of its tensor products, strip labels being neither closure nor local labels. -/
theorem coreWordsAtK_walkVisits (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (carries : Fin S.coupons → Bool) {V : Type} (node : V → CExpr S)
    (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)
    (hCL : ∀ v f g, node (armCL v f g) = f) (hCR : ∀ v f g, node (armCR v f g) = g)
    (hTL : ∀ v f g, node (armTL v f g) = f) (hTR : ∀ v f g, node (armTR v f g) = g) {v₀ v : V}
    (h : WalkVisits carries (isLeafC leafL) node armCL armCR armTL armTR v₀ v)
    (h₀ : CoreWordsAtK ws closeL localL stripL leafL (node v₀)) :
    CoreWordsAtK ws closeL localL stripL leafL (node v) := by
  induction h with
  | root => exact h₀
  | compL _ hn _ ih =>
      rw [hCL]
      rw [hn] at ih
      exact coreWordsAtK_compL ih
  | compR _ hn _ ih =>
      rw [hCR]
      rw [hn] at ih
      exact coreWordsAtK_compR hdisj ih
  | tensorL _ hn ih =>
      rw [hTL]
      rw [hn] at ih
      exact coreWordsAtK_tensorL ih
  | tensorR _ hn ih =>
      rw [hTR]
      rw [hn] at ih
      exact coreWordsAtK_tensorR ih

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}

/-- **The outer words at every visit reached in the walk of an island core with independent leg addresses**
(Lemma 14.22; the premise `hpw` of the native facts of the core). -/
theorem probeWords_coreReachedK (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (carries : Fin S.coupons → Bool) {u₀ w : CoreVisit.Of Wk}
    (hcore : IslandCoreCK closeL localL stripL leafL u₀.row.node)
    (hp : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) u₀.row.node)
    (h : CoreReached Wk leafL carries u₀ w) :
    ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) w.row.node :=
  probeWords_of_coreWordsAtK (coreWordsAtK_walkVisits hdisj carries (fun v : CoreVisit.Of Wk => v.row.node) _ _ _ _
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h (Or.inl ⟨hp, Or.inr hcore⟩))

end Reached

end SymPlGH.Record.Direct
