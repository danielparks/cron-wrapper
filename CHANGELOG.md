# Change log

All notable changes to this project will be documented in this file.

## main branch

### Features

* Initial release.

### Bugs

* Interpret `cron-wrapper run echo -X` as `cron-wrapper run -- echo -X` rather than `cron-wrapper run -X echo` (thanks to [@chuchiajui] for [rederr PR #80]).

[@chuchiajui]: https://github.com/chuchiajui
[PR #80]: https://github.com/danielparks/rederr/pull/80
