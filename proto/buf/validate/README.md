# Vendored `buf/validate/validate.proto`

The standard [protovalidate](https://protovalidate.com/) rule options
(`buf.validate.field`, `buf.validate.message`, `buf.validate.oneof`), vendored
so that `protoc` can resolve them from the same proto path as
`hive/domain/v1/options.proto`.

- Upstream: https://github.com/bufbuild/protovalidate
- Path in upstream: `proto/protovalidate/buf/validate/validate.proto`
- Tag: `v1.3.0`
- sha256 of the file as vendored:
  `27e32fd4f04c45c6f7d7f5b4fc2d8a480d2023558258a6b569bd3e687808c02a`

The file is copied byte for byte; its Apache-2.0 licence header is untouched.
`LICENSE` beside it is the licence file of the same tag.
hive-domain reads only the rule options it understands (`buf.validate.field`
and, through it, the scalar rule messages); a rule the neutral type algebra
cannot hold yet fails generation by name rather than being dropped.

To refresh: take the newest stable `v1.x` tag, copy the file from that tag over
this one, and update the tag and sha256 above. Copy `LICENSE` from that tag too,
here and to `resources/META-INF/hive-domain/LICENSE-Apache-2.0.txt`, and update
the tag and the copyright line in `THIRD-PARTY-NOTICES.md` and its copy beside
that file.
