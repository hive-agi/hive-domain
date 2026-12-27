// Every row of the quint adapter's table, once, so that the table is proved
// against the parser and the type checker rather than asserted in prose.
//
// hive-domain.adapter.quint-rows-test renders these same types through
// `hive-domain.adapter.quint` and requires its module to be this file; keep the
// two in step.
//
// Five facts this file had to be written to discover, each of them a trap:
//   - a lone sum constructor does not parse without a leading `|`;
//   - a constructor name is a module-wide name, so an enum's constructors are
//     prefixed with the type name or two enums sharing a member collide;
//   - `Set(...)` of constructors that carry payloads does not unify unless the
//     payloads have one type, so only a nullary constructor set is emitted;
//   - a negative bound needs parentheses;
//   - `type X = X` is a cycle, so a `:ref` to a type its own name would give it
//     takes that type's text instead of naming itself.
module type_rows {
  type Option[a] = Some(a) | None

  // :int -- Bounds are not a type in Quint. A type with both a minimum and a
  // maximum also emits `_values`.
  type RowQuantity = int
  pure val RowQuantity_values = (0).to(9)

  // the same, with a negative minimum
  type RowSigned = int
  pure val RowSigned_values = (-20).to(5)

  // :bool
  type RowEnabled = bool

  // :string -- length and the pattern are not expressible, so nothing is added.
  type RowLabel = str

  // :enum -- one constructor per member, the type name in front of the upper
  // camel case member name, and the members as a `_values` set.
  type RowLedgerEntryState = RowLedgerEntryStatePending | RowLedgerEntryStateSettled
  pure val RowLedgerEntryState_values = Set(RowLedgerEntryStatePending, RowLedgerEntryStateSettled)

  // an enum of one member
  type RowSingleArm = | RowSingleArmOnly
  pure val RowSingleArm_values = Set(RowSingleArmOnly)

  // :list
  type RowLine = List[RowQuantity]

  // :map
  type RowTotals = str -> RowQuantity

  // :record, field names in lower camel case
  type RowLineItem = { sku: str, quantity: RowQuantity, enabled: RowEnabled }

  // an optional field is Option[T]
  type RowBasket = { note: Option[RowLabel], items: RowLine }

  // :sum -- the sum is a type of its own, one constructor per variant carrying
  // the variant's type, and the record holds it in ONE field named after the
  // variants: the sum itself when it is required, `Option[sum]` when it is
  // optional. The variants never appear as fields of their own.
  type RowSettlement = { id: str, cardCash: RowSettlementVariant1, reasonVoid: Option[RowSettlementVariant2] }
  type RowSettlementVariant2 = RowSettlementVariant2Reason(str) | RowSettlementVariant2Void(bool)
  type RowSettlementVariant1 = RowSettlementVariant1Card(RowLineItem) | RowSettlementVariant1Cash(RowQuantity)

  // :ref -- the referenced type's name
  type RowSettled = RowSettlement

  // where the ref would share the referenced type's name, the referenced type's
  // text instead, because `type X = X` is a cycle
  type RowsSettled = RowSettlement
}
