/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Weyl
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.CharP

@[expose] public section

/-!
# Block vectors, block-diagonal matrices and intertwiners

Vectors on `Fin p × β` are split into `p` blocks: `ins k w` is the vector
supported on block `k` with entries `w`, and `blk f k` reads off block `k`.
`lift c` is the block-diagonal matrix with every block equal to `c`; it is a
ring homomorphism.

`Intw φ A A'` means `A * φ = φ * A'`. It is closed under the ring
operations, so every expression built from the central data
(`aP`, `uP`, `tP`, `GP`, `XP`, `LP`) intertwines.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset

instance neZero_of_fact_prime (p : ℕ) [hp : Fact p.Prime] : NeZero p :=
  ⟨hp.out.ne_zero⟩

instance nonempty_fin_of_fact_prime (p : ℕ) [hp : Fact p.Prime] : Nonempty (Fin p) :=
  ⟨⟨0, hp.out.pos⟩⟩

section Blocks

variable {F : Type*} [Field F] {p : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- The vector supported on block `k`, with entries `w` there. -/
def ins (k : Fin p) (w : β → F) : Fin p × β → F :=
  fun x => if x.1 = k then w x.2 else 0

/-- Block `k` of a vector. -/
def blk (f : Fin p × β → F) (k : Fin p) : β → F := fun j => f (k, j)

omit [Fintype β] [DecidableEq β] in
@[simp] theorem blk_ins_self (k : Fin p) (w : β → F) : blk (ins k w) k = w := by
  ext j; simp [blk, ins]

omit [Fintype β] [DecidableEq β] in
theorem blk_ins_ne {k l : Fin p} (h : l ≠ k) (w : β → F) : blk (ins k w) l = 0 := by
  ext j; simp [blk, ins, h]

omit [Fintype β] [DecidableEq β] in
theorem ins_add (k : Fin p) (w w' : β → F) : ins k (w + w') = ins k w + ins k w' := by
  ext x; simp only [ins, Pi.add_apply]; split_ifs <;> simp

omit [Fintype β] [DecidableEq β] in
theorem ins_sub (k : Fin p) (w w' : β → F) : ins k (w - w') = ins k w - ins k w' := by
  ext x; simp only [ins, Pi.sub_apply]; split_ifs <;> simp

omit [Fintype β] [DecidableEq β] in
theorem ins_smul (k : Fin p) (c : F) (w : β → F) : ins k (c • w) = c • ins k w := by
  ext x; simp only [ins, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

omit [Fintype β] [DecidableEq β] in
@[simp] theorem ins_zero (k : Fin p) : ins k (0 : β → F) = 0 := by
  ext x; simp [ins]

theorem ins_injective (k : Fin p) : Function.Injective (ins (F := F) (β := β) k) := by
  intro w w' h
  have := congrArg (fun f => blk f k) h
  simpa using this

omit [Fintype β] [DecidableEq β] in
theorem sum_ins (f : Fin p × β → F) : f = ∑ k, ins k (blk f k) := by
  ext ⟨l, j⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · simp [ins, blk]
  · intro k _ hk; simp [ins, Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ l) h

variable {α : Type*} [Fintype α]

theorem diagonal_ins (d : Fin p × β → F) (k : Fin p) (w : β → F) :
    diagonal d *ᵥ ins k w = ins k ((fun j => d (k, j)) * w) := by
  ext ⟨l, j⟩
  simp only [mulVec_diagonal, ins, Pi.mul_apply]
  split_ifs with h
  · subst h; rfl
  · simp

omit [DecidableEq β] [Fintype α] in
theorem mulVec_ins (A : Matrix α (Fin p × β) F) (k : Fin p) (w : β → F) :
    A *ᵥ ins k w = (Matrix.of fun r j => A r (k, j)) *ᵥ w := by
  ext r
  simp only [mulVec, dotProduct, ins, Fintype.sum_prod_type, of_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem ext_ins {A B : Matrix α (Fin p × β) F}
    (h : ∀ k w, A *ᵥ ins k w = B *ᵥ ins k w) : A = B := by
  ext r ⟨k, j⟩
  have := congrFun (h k (Pi.single j 1)) r
  rw [mulVec_ins, mulVec_ins, mulVec_single_one, mulVec_single_one] at this
  simpa using this

/-- The block-diagonal matrix with every block equal to `c`. -/
def liftHom (F : Type*) [Field F] (p : ℕ) (β : Type*) [Fintype β] [DecidableEq β] :
    Matrix β β F →+* Matrix (Fin p × β) (Fin p × β) F :=
  (reindexAlgEquiv F F (Equiv.prodComm β (Fin p))).toRingEquiv.toRingHom.comp
    ((blockDiagonalRingHom β (Fin p) F).comp (Pi.constRingHom (Fin p) _))

theorem liftHom_apply (c : Matrix β β F) (x y : Fin p × β) :
    liftHom F p β c x y = if x.1 = y.1 then c x.2 y.2 else 0 := by
  obtain ⟨k, i⟩ := x
  obtain ⟨l, j⟩ := y
  simp [liftHom, blockDiagonal_apply]

theorem liftHom_ins (c : Matrix β β F) (k : Fin p) (w : β → F) :
    liftHom F p β c *ᵥ ins k w = ins k (c *ᵥ w) := by
  rw [mulVec_ins]
  ext ⟨l, i⟩
  simp only [mulVec, dotProduct, of_apply, liftHom_apply, ins]
  split_ifs <;> simp

theorem liftHom_injective [NeZero p] :
    Function.Injective (liftHom F p β) := by
  intro c d h
  ext i j
  have := congrFun (congrFun h (0, i)) (0, j)
  simpa [liftHom_apply] using this

end Blocks

/-! ## Intertwiners -/

section Intw

variable {F : Type*} [Field F] {α β : Type*} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

/-- `A * φ = φ * A'`. -/
def Intw (φ : Matrix α β F) (A : Matrix α α F) (A' : Matrix β β F) : Prop :=
  A * φ = φ * A'

variable {φ : Matrix α β F}

theorem Intw.one : Intw φ 1 1 := by simp [Intw]

omit [DecidableEq α] [DecidableEq β] in
theorem Intw.mul {A B : Matrix α α F} {A' B' : Matrix β β F}
    (hA : Intw φ A A') (hB : Intw φ B B') : Intw φ (A * B) (A' * B') := by
  unfold Intw at *
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

omit [DecidableEq α] [DecidableEq β] in
theorem Intw.add {A B : Matrix α α F} {A' B' : Matrix β β F}
    (hA : Intw φ A A') (hB : Intw φ B B') : Intw φ (A + B) (A' + B') := by
  unfold Intw at *
  rw [Matrix.add_mul, Matrix.mul_add, hA, hB]

omit [DecidableEq α] [DecidableEq β] in
theorem Intw.neg {A : Matrix α α F} {A' : Matrix β β F}
    (hA : Intw φ A A') : Intw φ (-A) (-A') := by
  unfold Intw at *
  rw [Matrix.neg_mul, Matrix.mul_neg, hA]

theorem Intw.sub {A B : Matrix α α F} {A' B' : Matrix β β F}
    (hA : Intw φ A A') (hB : Intw φ B B') : Intw φ (A - B) (A' - B') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hA.add hB.neg

theorem Intw.pow {A : Matrix α α F} {A' : Matrix β β F}
    (hA : Intw φ A A') (n : ℕ) : Intw φ (A ^ n) (A' ^ n) := by
  induction n with
  | zero => simpa using (Intw.one (φ := φ))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hA

omit [DecidableEq α] [DecidableEq β] in
theorem Intw.sum {ι : Type*} (s : Finset ι) {A : ι → Matrix α α F}
    {A' : ι → Matrix β β F} (h : ∀ i ∈ s, Intw φ (A i) (A' i)) :
    Intw φ (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  unfold Intw at *
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl h

variable (p M : ℕ)

theorem Intw.aP {c : Matrix α α F} {c' : Matrix β β F} (h : Intw φ c c') :
    Intw φ (aP p M c) (aP p M c') := h.pow _

theorem Intw.uP {c : Matrix α α F} {c' : Matrix β β F} (h : Intw φ c c') :
    Intw φ (uP p M c) (uP p M c') := h.sub (h.pow _)

theorem Intw.tP {c d : Matrix α α F} {c' d' : Matrix β β F}
    (hc : Intw φ c c') (hd : Intw φ d d') :
    Intw φ (tP p M c d) (tP p M c' d') :=
  (Intw.sum _ (fun _ _ => ((hc.uP p M).mul (hd.uP p M)).pow _)).neg

theorem Intw.GP {c d : Matrix α α F} {c' d' : Matrix β β F}
    (hc : Intw φ c c') (hd : Intw φ d d') :
    Intw φ (GP p M c d) (GP p M c' d') :=
  ((Intw.sum _ (fun _ _ => ((hc.tP p M hd).pow _).pow _)).neg).mul (hd.uP p M)

theorem Intw.XP {P : Matrix α α F} {P' : Matrix β β F} (h : Intw φ P P') :
    Intw φ (XP p M P) (XP p M P') := h.sub ((h.pow p).aP p M)

theorem Intw.LP {P Q : Matrix α α F} {P' Q' : Matrix β β F}
    (hP : Intw φ P P') (hQ : Intw φ Q Q') :
    Intw φ (LP p M P Q) (LP p M P' Q') :=
  ((hP.XP p M).mul (hQ.XP p M)).sub ((hP.pow p).tP p M (hQ.pow p))

/-- Ring homomorphisms commute with the central data. -/
theorem map_tP {S T : Type*} [Ring S] [Ring T] (f : S →+* T) (c d : S) :
    f (tP p M c d) = tP p M (f c) (f d) := by
  simp [tP, uP, map_neg, map_sum, map_pow, map_mul, map_sub]

theorem map_GP {S T : Type*} [Ring S] [Ring T] (f : S →+* T) (c d : S) :
    f (GP p M c d) = GP p M (f c) (f d) := by
  simp only [GP, map_mul, map_neg, map_sum, map_pow, map_tP]
  simp [uP]

theorem map_aP {S T : Type*} [Ring S] [Ring T] (f : S →+* T) (c : S) :
    f (aP p M c) = aP p M (f c) := by simp [aP]

theorem map_uP {S T : Type*} [Ring S] [Ring T] (f : S →+* T) (c : S) :
    f (uP p M c) = uP p M (f c) := by simp [uP]

end Intw

end WeylTransferFiniteFields.Proofs
