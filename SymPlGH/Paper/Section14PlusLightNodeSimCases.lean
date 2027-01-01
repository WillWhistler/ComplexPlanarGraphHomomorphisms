module

public import SymPlGH.Paper.Section14PlusLightNodeSimMaps
public import SymPlGH.Paper.Section14PlusKeyCover

/-!
# The step of the simulation at the nodes without maps of rotated forms (Lemma 14.36, with Lemma 14.43)

The step of the induction of the simulation with the counts (`NodeSimStepC`) at every node of the expressions other
than the map of a rotated form, a detached tree, a cup placed in a front and a rotation: a fixed tensor, a cup, an
identity, a juxtaposition, a tensor product, an application, a composite, a closing, a bend, a scalar, a transport.
The hypotheses (`LightHyps`): the set `A` is nonempty and joined, leaves free every list of keys without keys of maps of
rotated forms and of their transports, and the identities and cups of ports agree as maps with those of the leaves of
their letters (`FreeOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram) {d : ℕ}

/-- **The hypotheses at the nodes without maps of rotated forms**: the set `A` of valuations is nonempty and joined
and leaves free every list of keys without keys of maps of rotated forms and of their transports; the identity of a
list of ports, of the string of a node and of the dual of the ports of items, and the cups of the string of a node and
of the dual of the ports of items, agree as maps with those of the leaves of their letters (the string of a node for the nodes of the
program). -/
structure LightHyps (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) : Prop where
  nonempty : A.Nonempty
  join : JoinClosed A
  free : ∀ ks : List PlusVarKey, (∀ k ∈ ks, ¬ k.IsRotTrans) → KeysFree A ks
  idLeaf : ∀ ps : List (ℕ × Bool), FreeOK Dt X (Cat.plusProgram ws) (Cat.idPorts ws ps)
    (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws ps)))
  ident : ∀ p : ℕ, p < ws.length → FreeOK Dt X (Cat.plusProgram ws) (.identity (Cat.flatAddr ws p, false))
    (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.flatW (ws.word p))))
  identBody : ∀ p : ℕ, p < ws.length → FreeOK Dt X (Cat.plusProgram ws) (.identity (Cat.flatAddr ws p, false))
    (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.flatW (ws.word p))))
      (.identity (Cat.emptyAddr ws, false)))
  cup : ∀ p : ℕ, p < ws.length → FreeOK Dt X (Cat.plusProgram ws) (.cup (Cat.flatAddr ws p, false))
    (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.flatW (ws.word p))))
  bendId : ∀ l : List Item, FreeOK Dt X (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (Cat.ports ws l)))
    (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (discLetters Cat ws (dualItems l))))
  bendCup : ∀ l : List Item, FreeOK Dt X (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts (Cat.ports ws l)))
    (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (discLetters Cat ws (dualItems l))))

/-! ## The keys of a local tensor -/

theorem legKeysAt_eq_of_leg {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
    (h : ∀ j o a, legT i j o a = legD i j o a) (j : ℕ) :
    ∀ (offset : ℕ) (w : Word), legKeysAt legT i j offset w = legKeysAt legD i j offset w
  | _, [] => rfl
  | offset, a :: rest => by
      simp only [legKeysAt, h, legKeysAt_eq_of_leg h j (offset + 1) rest]

theorem legKeysAt_not_rotTrans (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ) :
    ∀ (offset : ℕ) (w : Word), ∀ k ∈ legKeysAt leg i j offset w, ¬ k.IsRotTrans
  | _, [] => fun k hk => absurd hk List.not_mem_nil
  | offset, a :: rest => fun k hk => by
      simp only [legKeysAt, List.mem_append, List.mem_map] at hk
      rcases hk with ⟨t, -, rfl⟩ | hk
      · exact id
      · exact legKeysAt_not_rotTrans leg i j (offset + 1) rest k hk

theorem occKeys_not_rotTrans (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ) (u v : Word) :
    ∀ k ∈ occKeys leg i j u v, ¬ k.IsRotTrans := by
  intro k hk
  simp only [occKeys, List.mem_append, List.mem_singleton] at hk
  rcases hk with (hk | rfl) | hk
  · exact legKeysAt_not_rotTrans leg i j 0 u k hk
  · exact id
  · exact legKeysAt_not_rotTrans leg i j u.length v k hk

/-! ## Parts of a single disc -/

variable (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (A : Set (PlusVarKey → Option (Fin d)))

/-- **The parts of a single disc simulate an expansion simulated by the disc.** -/
theorem partsSim_discParts {c : Option (CExpr P.R.signature)} {k kd : List PlusVarKey}
    {Δ : Disc Letter (Section14Composite.Piece P)}
    (h : ∀ x, c = some x → PTSim Dt X (Cat.plusProgram ws) A x k (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) kd) :
    PartsSim Cat ws Dt X A c k (discParts Δ) (KeyParts.ofDisc kd) := by
  unfold PartsSim
  refine ⟨fun x Δ' hx hΔ => ?_, fun x b hx hb => ?_, fun x t hx ht => ?_⟩
  · simp only [discParts, Option.some.injEq] at hΔ
    subst hΔ
    exact h x hx
  · simp only [discParts, Option.some.injEq] at hb
    subst hb
    exact ptSim_body_of_disc Cat ws Dt X A x k kd Δ (h x hx)
  · simp [discParts] at ht

theorem partsSim_none {c : Option (CExpr P.R.signature)} {k : List PlusVarKey} (kp : KeyParts) :
    PartsSim Cat ws Dt X A c k ⟨none, none, none⟩ kp := by
  unfold PartsSim
  exact ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

/-- **A composite of two nodes** simulates the composite of the expansions. -/
theorem partsSim_compParts (hA : JoinClosed A) {x y : CExpr P.R.signature} {ka km : List PlusVarKey}
    {na nm : NodeParts P} {kpa kpm : KeyParts}
    (ha : PartsSim Cat ws Dt X A (some x) ka na kpa) (hm : PartsSim Cat ws Dt X A (some y) km nm kpm)
    (ca : PartsCount Cat ws X (some x) ka na kpa) :
    PartsSim Cat ws Dt X A (some (.comp x y)) (ka ++ km) (compParts Cat ws na nm) (KeyParts.comp kpa kpm) := by
  unfold compParts KeyParts.comp
  rcases hp : na.port with _ | l
  · exact partsSim_none Cat ws Dt X A _
  rcases hb : nm.body with _ | b
  · exact partsSim_none Cat ws Dt X A _
  simp only
  split_ifs
  · refine partsSim_discParts Cat ws Dt X A fun x' hx' => ?_
    simp only [Option.some.injEq] at hx'
    subst hx'
    exact ptSim_comp Dt X _ hA (ha.2.2 x l rfl hp) (hm.2.1 y b rfl hb) (ca.1 x rfl) (ca.2.2.2.1 l hp)
  · exact partsSim_none Cat ws Dt X A _

theorem partsSim_of_text {c : Option (CExpr P.R.signature)} {k : List PlusVarKey} {np : NodeParts P} {kp : KeyParts}
    (h : ∀ x, c = some x → PartsSim Cat ws Dt X A (some x) k np kp) : PartsSim Cat ws Dt X A c k np kp := by
  unfold PartsSim
  refine ⟨fun x Δ hx hΔ => ?_, fun x b hx hb => ?_, fun x t hx ht => ?_⟩
  · exact (h x hx).1 x Δ rfl hΔ
  · exact (h x hx).2.1 x b rfl hb
  · exact (h x hx).2.2 x t rfl ht

/-- **The parts of a local tensor simulate it**, on keys free in `A` counting its variables. -/
theorem partsSim_localParts {x : CExpr P.R.signature} {k : List PlusVarKey} (U V : Word) (hfree : KeysFree A k)
    (hc : plusVarCount x = k.length) :
    PartsSim Cat ws Dt X A (some x) k (localParts x U V) ⟨k, k, k⟩ := by
  have hD : PTSim Dt X (Cat.plusProgram ws) A x k
      (flatten Cat ws (Disc.term (plusKinds Cat ws)
        (.local U (some (.atom (localPiece x U V))) (.leg V .nil)))) k := by
    have h1 := ptSim_comp_valueOne Dt X (Cat.plusProgram ws) (ptSim_refl Dt X (Cat.plusProgram ws) A x k hfree)
      (valueOne_tensor Dt X (Cat.plusProgram ws)
        (valueOne_idPorts Cat ws Dt X (Cat.plusProgram ws) (Section14Composite.leafPorts Cat ws V))
        (valueOne_idPorts Cat ws Dt X (Cat.plusProgram ws) [])) hc
    rw [List.append_nil] at h1
    exact h1
  unfold PartsSim
  refine ⟨fun x' Δ hx hΔ => ?_, fun x' b hx hb => ?_, fun x' t hx ht => ?_⟩ <;>
    simp only [Option.some.injEq] at hx <;> subst hx
  · simp only [localParts, Option.some.injEq] at hΔ
    subst hΔ
    exact hD
  · simp only [localParts, Option.some.injEq] at hb
    subst hb
    exact ptSim_body_of_disc Cat ws Dt X A x k k _ hD
  · simp only [localParts, Option.some.injEq] at ht
    subst ht
    exact ptSim_refl Dt X _ A x k hfree

/-! ## The nodes -/

variable (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item))
  (G : List ℕ)
  (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ →
    Option (Disc Letter (Section14Composite.Piece P)))
  (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ)

/-- **The step at a fixed tensor.** -/
theorem nodeSimStepC_fixed (h : LightHyps Cat ws Dt X A) (t : ℕ) (s g : List ℕ) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.fixed t s g) := by
  intro hleg env penv envK envKP _ _
  have hl := hleg fun _ _ _ _ he => ENode.noConfusion he
  have hl' : legT i = legD i := funext fun j => funext fun o => funext fun a => hl j o a
  have hocc : Cat.occSelAt ws legT i 0 (Cat.fixed t (legWord ws s) (legWord ws g)) (Cat.flatW (legWord ws s))
      (Cat.flatW (legWord ws g)) = Cat.occSelAt ws legD i 0 (Cat.fixed t (legWord ws s) (legWord ws g))
      (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)) := by
    simp only [PlusCatalogue.occSelAt, PlusCatalogue.occAt, hl']
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodePartsWith, nodeParts, nodeDiscKeys]
  rw [hocc, occKeys_congr hl]
  split
  · rename_i x hx
    rw [hx]
    exact partsSim_localParts Cat ws Dt X A _ _ (h.free _ (occKeys_not_rotTrans legD i 0 _ _))
      (plusVarCount_occAt Cat ws hx)
  · exact partsSim_none Cat ws Dt X A _

/-- **The step at a fixed map.** -/
theorem nodeSimStepC_fixedMap (h : LightHyps Cat ws Dt X A) (t : ℕ) (s g : List ℕ) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.fixedMap t s g) := by
  intro hleg env penv envK envKP _ _
  have hl := hleg fun _ _ _ _ he => ENode.noConfusion he
  have hl' : legT i = legD i := funext fun j => funext fun o => funext fun a => hl j o a
  have hocc : Cat.occSelAt ws legT i 0 (Cat.fixed t (legWord ws s) (legWord ws g)) (Cat.flatW (legWord ws s))
      (Cat.flatW (legWord ws g)) = Cat.occSelAt ws legD i 0 (Cat.fixed t (legWord ws s) (legWord ws g))
      (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)) := by
    simp only [PlusCatalogue.occSelAt, PlusCatalogue.occAt, hl']
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodePartsWith, nodeParts, nodeDiscKeys]
  rw [hocc, occKeys_congr hl]
  split
  · rename_i x hx
    rw [hx]
    exact partsSim_localParts Cat ws Dt X A _ _ (h.free _ (occKeys_not_rotTrans legD i 0 _ _))
      (plusVarCount_occAt Cat ws hx)
  · exact partsSim_none Cat ws Dt X A _

/-- **The step at a cup.** -/
theorem nodeSimStepC_cup (h : LightHyps Cat ws Dt X A) {p : ℕ} (hp : p < ws.length) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.cup p) := by
  intro _ env penv envK envKP _ _
  have hc := ptSim_of_freeOK Dt X _ h.nonempty (A := A) (h.cup p hp)
  unfold PartsSim
  refine ⟨fun x Δ hx hΔ => ?_, fun x b hx hb => ?_, fun x t hx ht => ?_⟩ <;>
    simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hx <;> subst hx
  · simp only [nodePartsWith, nodeParts, Option.some.injEq] at hΔ
    subst hΔ
    exact hc
  · simp only [nodePartsWith, nodeParts, Option.some.injEq] at hb
    subst hb
    exact ptSim_body_of_disc Cat ws Dt X A _ [] [] _ hc
  · simp only [nodePartsWith, nodeParts, Option.some.injEq] at ht
    subst ht
    exact hc

/-- **The step at an identity.** -/
theorem nodeSimStepC_ident (h : LightHyps Cat ws Dt X A) {p : ℕ} (hp : p < ws.length) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.ident p) := by
  intro _ env penv envK envKP _ _
  unfold PartsSim
  refine ⟨fun x Δ hx hΔ => ?_, fun x b hx hb => ?_, fun x t hx ht => ?_⟩ <;>
    simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hx <;> subst hx
  · simp [nodePartsWith, nodeParts] at hΔ
  · simp only [nodePartsWith, nodeParts, Option.some.injEq] at hb
    subst hb
    exact ptSim_of_freeOK Dt X _ h.nonempty (h.identBody p hp)
  · simp only [nodePartsWith, nodeParts, Option.some.injEq] at ht
    subst ht
    exact ptSim_of_freeOK Dt X _ h.nonempty (h.ident p hp)

/-- **The step at a scalar times a node.** -/
theorem nodeSimStepC_scalar (c a : ℕ) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.scalar c a) := by
  intro _ env penv envK envKP _ hsim
  exact hsim a

/-- **The step at a transport**: the family of discs has no parts there. -/
theorem nodeSimStepC_transport (p w : ℕ) (inv : Bool) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.transport p w inv) := by
  intro _ env penv envK envKP _ _
  exact partsSim_none Cat ws Dt X A _

/-- **The step at a juxtaposition.** -/
theorem nodeSimStepC_juxt (h : LightHyps Cat ws Dt X A) (a b : ℕ) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.juxt a b) := by
  intro _ env penv envK envKP hcnt hsim
  unfold PartsSim
  refine ⟨fun z Δ hz hΔ => ?_, fun z bo hz hb => ?_, fun z t hz ht => ?_⟩ <;>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz <;>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
  · simp only [nodePartsWith, nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
    obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
    exact ptSim_tensor Dt X _ h.join ((hsim a).1 x da hx hda)
      (ptSim_body_of_disc Cat ws Dt X A y _ _ db ((hsim b).1 y db hy hdb)) ((hcnt a).1 x hx) ((hcnt a).2.1 da hda)
  · simp only [nodePartsWith, nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨ba, hba, bb, hbb, rfl⟩ := hb
    exact PTSim.trans_denTo Dt X _
      (ptSim_tensor Dt X _ h.join ((hsim a).2.1 x ba hx hba) ((hsim b).2.1 y bb hy hbb) ((hcnt a).1 x hx)
        ((hcnt a).2.2.1 ba hba))
      (denTo_body_append Cat ws Dt X bb ba _ _ ((hcnt a).2.2.1 ba hba)) (fun _ hk => hk)
  · simp [nodePartsWith, nodeParts] at ht

/-- **The step at a tensor product of maps.** -/
theorem nodeSimStepC_mtensor (h : LightHyps Cat ws Dt X A) (a b : ℕ) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.mtensor a b) := by
  intro _ env penv envK envKP hcnt hsim
  unfold PartsSim
  refine ⟨fun z Δ hz hΔ => ?_, fun z bo hz hb => ?_, fun z t hz ht => ?_⟩ <;>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz <;>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
  · simp only [nodePartsWith, nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
    obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
    exact ptSim_tensor Dt X _ h.join ((hsim a).1 x da hx hda)
      (ptSim_body_of_disc Cat ws Dt X A y _ _ db ((hsim b).1 y db hy hdb)) ((hcnt a).1 x hx) ((hcnt a).2.1 da hda)
  · simp only [nodePartsWith, nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨ba, hba, bb, hbb, rfl⟩ := hb
    exact PTSim.trans_denTo Dt X _
      (ptSim_tensor Dt X _ h.join ((hsim a).2.1 x ba hx hba) ((hsim b).2.1 y bb hy hbb) ((hcnt a).1 x hx)
        ((hcnt a).2.2.1 ba hba))
      (denTo_body_append Cat ws Dt X bb ba _ _ ((hcnt a).2.2.1 ba hba)) (fun _ hk => hk)
  · simp only [nodePartsWith, nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨pa, hpa, pb, hpb, rfl⟩ := ht
    exact ptSim_tensor Dt X _ h.join ((hsim a).2.2 x pa hx hpa) ((hsim b).2.2 y pb hy hpb) ((hcnt a).1 x hx)
      ((hcnt a).2.2.2.1 pa hpa)

/-- **The step at a map applied to a node.** -/
theorem nodeSimStepC_apply (h : LightHyps Cat ws Dt X A) (m a : ℕ) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.apply m a) := by
  intro _ env penv envK envKP hcnt hsim
  refine partsSim_of_text Cat ws Dt X A fun z hz => ?_
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  have ha := hsim a
  have hm := hsim m
  have ca := hcnt a
  rw [hx] at ha ca
  rw [hy] at hm
  exact partsSim_compParts Cat ws Dt X A h.join ha hm ca

/-- **The step at a composite of two nodes.** -/
theorem nodeSimStepC_mcomp (h : LightHyps Cat ws Dt X A) (a b : ℕ) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.mcomp a b) := by
  intro _ env penv envK envKP hcnt hsim
  refine partsSim_of_text Cat ws Dt X A fun z hz => ?_
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  have ha := hsim a
  have hb := hsim b
  have ca := hcnt a
  have cb := hcnt b
  rw [hx] at ha ca
  rw [hy] at hb cb
  have hcomp := partsSim_compParts Cat ws Dt X A h.join ha hb ca
  simp only [nodeTextKeys, nodePartsWith, nodeParts, nodeDiscKeys, regroupParts]
  rcases hd : (penv a).disc with _ | Δ <;> rcases ht : (penv b).port with _ | t <;>
    rcases hT : (legs b).map Prod.snd with _ | T <;> simp only <;> try exact hcomp
  split_ifs with hcond
  · refine partsSim_discParts Cat ws Dt X A fun x' hx' => ?_
    simp only [Option.some.injEq] at hx'
    subst hx'
    exact ptSim_comp_idle Dt X _ (ha.1 x Δ rfl hd) (hb.2.2 y t rfl ht)
      (valueOne_flatten Cat ws Dt X _ t hcond.1) (cb.2.2.2.2 t ht hcond.1) (ca.1 x rfl)
  · exact hcomp

/-- **The step at the closing of a node.** -/
theorem nodeSimStepC_close (h : LightHyps Cat ws Dt X A) (a n p : ℕ) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.close a n p) := by
  intro _ env penv envK envKP hcnt hsim
  refine partsSim_of_text Cat ws Dt X A fun z hz => ?_
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
  obtain ⟨x, hx, la, hla, c, hc, dd, hdd, rfl⟩ := hz
  simp only [nodeTextKeys, nodePartsWith, nodeParts, nodeDiscKeys, hla, hc, hdd, Option.bind, Option.map]
  rcases hda : (penv a).disc with _ | da
  · exact partsSim_none Cat ws Dt X A _
  simp only
  refine partsSim_discParts Cat ws Dt X A fun x' hx' => ?_
  simp only [Option.some.injEq] at hx'
  subst hx'
  have hr := ptSim_tensor Dt X _ h.join (ptSim_of_freeOK Dt X _ h.nonempty (h.idLeaf (Cat.ports ws c.1)))
    (ptSim_tensor Dt X _ h.join
      (ptSim_refl Dt X _ A (.cap (Cat.flatAddr ws p, true)) [] (keysFree_nil h.nonempty))
      (ptSim_of_freeOK Dt X _ h.nonempty (h.idLeaf (Cat.ports ws dd.2))) rfl rfl)
    (plusVarCount_idPorts Cat ws _) (plusVarCount_idPorts Cat ws _)
  have hs := ptSim_comp Dt X _ h.join ((hsim a).1 x da hx hda) hr ((hcnt a).1 x hx) ((hcnt a).2.1 da hda)
  simp only [List.append_nil] at hs
  exact hs

/-- **The step at a bend.** -/
theorem nodeSimStepC_bend (h : LightHyps Cat ws Dt X A) (a n : ℕ) :
    NodeSimStepC Cat K ws Dt X A legT legD legs (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e)
      rotT rotD i (.bend a n) := by
  intro _ env penv envK envKP hcnt hsim
  refine partsSim_of_text Cat ws Dt X A fun z hz => ?_
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
  obtain ⟨x, hx, la, hla, c, hc, rfl⟩ := hz
  simp only [nodeTextKeys, nodePartsWith, nodeParts, nodeDiscKeys, hla, hc, Option.bind]
  rcases hda : (penv a).disc with _ | da
  · exact partsSim_none Cat ws Dt X A _
  simp only
  refine partsSim_discParts Cat ws Dt X A fun x' hx' => ?_
  simp only [Option.some.injEq] at hx'
  subst hx'
  have hr₁ := ptSim_tensor Dt X _ h.join (ptSim_of_freeOK Dt X _ h.nonempty (h.bendCup c.1))
    (ptSim_of_freeOK Dt X _ h.nonempty (h.idLeaf (Cat.ports ws c.2))) (plusVarCount_cupPorts Cat ws _)
    (plusVarCount_cupPorts Cat ws _)
  have hr₂ := ptSim_tensor Dt X _ h.join (ptSim_of_freeOK Dt X _ h.nonempty (h.bendId c.1))
    (ptSim_body_of_disc Cat ws Dt X A x _ _ da ((hsim a).1 x da hx hda)) (plusVarCount_idPorts Cat ws _)
    (plusVarCount_idPorts Cat ws _)
  have hs := ptSim_comp Dt X _ h.join hr₁ hr₂
    (by simp [plusVarCount, plusVarCount_cupPorts, plusVarCount_idPorts])
    (by simp [plusVarCount, plusVarCount_cupPorts, plusVarCount_idPorts])
  simp only [List.append_nil, List.nil_append] at hs
  exact hs

/-! ## All nodes but the maps of rotated forms, the detached trees, the cups in fronts and the rotations -/

/-- **The step at every node**, the maps of rotated forms, the detached trees, the cups placed in fronts and the
rotations given, at a node whose nodes of the program lie on it. -/
theorem nodeSimStepC_light (h : LightHyps Cat ws Dt X A)
    (hrot : ∀ tR tL j k, NodeSimStepC Cat K ws Dt X A legT legD legs
      (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e) rotT rotD i (.rotMap tR tL j k))
    (hdet : ∀ t w, NodeSimStepC Cat K ws Dt X A legT legD legs
      (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e) rotT rotD i (.detached t w))
    (hpc : ∀ p a n, NodeSimStepC Cat K ws Dt X A legT legD legs
      (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e) rotT rotD i (.placeCup p a n))
    (hrt : ∀ a k, NodeSimStepC Cat K ws Dt X A legT legD legs
      (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e) rotT rotD i (.rotate a k)) :
    ∀ e : ENode, e.NodesBelow ws.length → NodeSimStepC Cat K ws Dt X A legT legD legs
      (fun penv i e => nodePartsWith Cat ws legD K legs G rmd penv i e) rotT rotD i e
  | .fixed t s g, _ => nodeSimStepC_fixed Cat K ws Dt X A legT legD legs G rmd rotT rotD i h t s g
  | .cup p, hb => nodeSimStepC_cup Cat K ws Dt X A legT legD legs G rmd rotT rotD i h hb
  | .juxt a b, _ => nodeSimStepC_juxt Cat K ws Dt X A legT legD legs G rmd rotT rotD i h a b
  | .placeCup p a n, _ => hpc p a n
  | .rotate a k, _ => hrt a k
  | .close a n p, _ => nodeSimStepC_close Cat K ws Dt X A legT legD legs G rmd rotT rotD i h a n p
  | .apply m a, _ => nodeSimStepC_apply Cat K ws Dt X A legT legD legs G rmd rotT rotD i h m a
  | .scalar c a, _ => nodeSimStepC_scalar Cat K ws Dt X A legT legD legs G rmd rotT rotD i c a
  | .fixedMap t s g, _ => nodeSimStepC_fixedMap Cat K ws Dt X A legT legD legs G rmd rotT rotD i h t s g
  | .transport p w inv, _ => nodeSimStepC_transport Cat K ws Dt X A legT legD legs G rmd rotT rotD i p w inv
  | .detached t w, _ => hdet t w
  | .mtensor a b, _ => nodeSimStepC_mtensor Cat K ws Dt X A legT legD legs G rmd rotT rotD i h a b
  | .mcomp a b, _ => nodeSimStepC_mcomp Cat K ws Dt X A legT legD legs G rmd rotT rotD i h a b
  | .bend a k, _ => nodeSimStepC_bend Cat K ws Dt X A legT legD legs G rmd rotT rotD i h a k
  | .ident p, hb => nodeSimStepC_ident Cat K ws Dt X A legT legD legs G rmd rotT rotD i h hb
  | .rotMap tR tL j k, _ => hrot tR tL j k

/-- **The step at every node of the family with seams**, the maps of rotated forms, the detached trees, the cups
placed in fronts and the rotations given. -/
theorem nodeSimStepC'_light (cands : Bool → List Letter) (h : LightHyps Cat ws Dt X A)
    (hrot : ∀ tR tL j k, NodeSimStepC' Cat K ws Dt X A legT legD legs G cands rotT rotD i (.rotMap tR tL j k))
    (hdet : ∀ t w, NodeSimStepC' Cat K ws Dt X A legT legD legs G cands rotT rotD i (.detached t w))
    (hpc : ∀ p a n, NodeSimStepC' Cat K ws Dt X A legT legD legs G cands rotT rotD i (.placeCup p a n))
    (hrt : ∀ a k, NodeSimStepC' Cat K ws Dt X A legT legD legs G cands rotT rotD i (.rotate a k)) :
    ∀ e : ENode, e.NodesBelow ws.length → NodeSimStepC' Cat K ws Dt X A legT legD legs G cands rotT rotD i e :=
  nodeSimStepC_light Cat K ws Dt X A legT legD legs G (rotMapDisc' Cat ws legD cands K legs) rotT rotD i h hrot hdet
    hpc hrt

/-! ## The hypotheses from the words of the ports -/

/-- **The letters of the dual of the ports of items are those of the dual items**, when the strings of the letters of
the kit are in the listed letters. -/
theorem pws_dualPorts_dualItems (hwl : ∀ a, ∀ x ∈ Cat.wl a, x ∈ Cat.letters) :
    ∀ l : List Item, Cat.pws ws (dualPorts (Cat.ports ws l)) = discLetters Cat ws (dualItems l)
  | [] => rfl
  | it :: l => by
      have hit : Cat.pws ws (Cat.itemPorts ws it.dual) = WordNode.dualWord (Cat.pws ws (Cat.itemPorts ws it)) := by
        cases it with
        | node i b => exact pws_dualPorts (Cat := Cat) (ws := ws) [(Cat.flatAddr ws i, b)]
        | wire a =>
            show Cat.pws ws (Section14Composite.leafPorts Cat ws (Cat.wl (a.1, !a.2))) =
              WordNode.dualWord (Cat.pws ws (Section14Composite.leafPorts Cat ws (Cat.wl a)))
            rw [pws_leafPorts _ (fun x hx => hwl _ x hx), pws_leafPorts _ (fun x hx => hwl _ x hx), Cat.wl_dual]
      have ih := pws_dualPorts_dualItems hwl l
      rw [pws_dualPorts] at ih ⊢
      have hd : dualItems (it :: l) = dualItems l ++ [it.dual] := by simp [dualItems]
      simp only [discLetters, hd, PlusCatalogue.ports, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
        List.append_nil, PlusCatalogue.pws] at ih hit ⊢
      rw [WordNode.dualWord_append, ih, hit]

/-- **The hypotheses at the nodes without maps of rotated forms from the words of the ports**: the words of all lists
of ports are in the listed letters, and so are the strings of the letters of the kit. -/
theorem LightHyps.of_words (hne : A.Nonempty) (hjoin : JoinClosed A)
    (hfree : ∀ ks : List PlusVarKey, (∀ k ∈ ks, ¬ k.IsRotTrans) → KeysFree A ks)
    (hlisted : ∀ ps : List (ℕ × Bool), Cat.Listed (Cat.pws ws ps))
    (hwl : ∀ a, ∀ x ∈ Cat.wl a, x ∈ Cat.letters)
    (hcup : ∀ p : ℕ, p < ws.length → FreeOK Dt X (Cat.plusProgram ws) (.cup (Cat.flatAddr ws p, false))
      (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.flatW (ws.word p)))))
    (hbendCup : ∀ l : List Item, FreeOK Dt X (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts (Cat.ports ws l)))
      (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (discLetters Cat ws (dualItems l))))) :
    LightHyps Cat ws Dt X A := by
  have hflat : ∀ p, p < ws.length →
      portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, false) = Cat.flatW (ws.word p) := fun p hp => by
    simp [portWordAt, Cat.word_flatAddr ws p hp, PlusCatalogue.flatW]
  have hflatL : ∀ p, p < ws.length → Cat.Listed (Cat.flatW (ws.word p)) := fun p hp => by
    have := hlisted [(Cat.flatAddr ws p, false)]
    rw [pws_cons, hflat p hp] at this
    simpa [PlusCatalogue.pws] using this
  have hflatW : ∀ p, p < ws.length → portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, false) =
      Cat.pws ws (Section14Composite.leafPorts Cat ws (Cat.flatW (ws.word p))) := fun p hp => by
    rw [pws_leafPorts _ (hflatL p hp), hflat p hp]
  exact
    { nonempty := hne
      join := hjoin
      free := hfree
      idLeaf := fun ps => freeOK_idPorts Cat ws Dt X (pws_leafPorts _ (hlisted ps)).symm
      ident := fun p hp => freeOK_identity_idPorts Cat ws Dt X (hflatW p hp)
      identBody := fun p hp => freeOK_identity_idPorts_empty Cat ws Dt X (hflatW p hp)
      cup := hcup
      bendId := fun l => freeOK_idPorts Cat ws Dt X
        (by rw [pws_dualPorts_dualItems Cat ws hwl]
            exact (pws_leafPorts (Cat := Cat) (ws := ws) _ (hlisted (Cat.ports ws (dualItems l)))).symm)
      bendCup := hbendCup }

end SymPlGH.Paper.Section14Record
